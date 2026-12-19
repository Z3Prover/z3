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
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.unit () Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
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
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 125 (Term_constr_id (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple2))
  :named constructor_distinct_FStar.Pervasives.Native.tuple2))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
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
(declare-fun uu___323 () Universe)
; universe local constant
(declare-fun uu___324 () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_d66be300efcda49b71ca69daf6d53507))
  :named @kick_partial_app_d66be300efcda49b71ca69daf6d53507))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_6d4bf637f75e4d6dd7ff9f4346e440ff))
  :named @kick_partial_app_6d4bf637f75e4d6dd7ff9f4346e440ff))


; Encoding query formula : forall (a: Type) (b: Type) (pa: FStar.PCM.pcm a) (pb: FStar.PCM.pcm b).
;   (* - Could not prove post-condition *)
;   forall (x: a & b) (y: a & b).
;     (let (x1, y1), (x2, y2) = x, y in
;       pa.p.composable x1 x2 /\ pb.p.composable y1 y2) <==>
;     (let (x1, y1), (x2, y2) = y, x in
;       pa.p.composable x1 x2 /\ pb.p.composable y1 y2)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let composable’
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
       (HasType @x0 (Tm_type uu___323))
       (HasType @x1 (Tm_type uu___324))
       (HasType @x2 (FStar.PCM.pcm uu___323 @x0))
       (HasType @x3 (FStar.PCM.pcm uu___324 @x1)))
      ;; def=FStar.PCM.fst(24,48-24,78); use=Pulse.Lib.PCM.Product.fst(37,27-37,73)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x4 (FStar.Pervasives.Native.tuple2 uu___323 uu___324 @x0 @x1))
          (HasType @x5 (FStar.Pervasives.Native.tuple2 uu___323 uu___324 @x0 @x1)))
         ;; def=FStar.PCM.fst(24,61-24,77); use=Pulse.Lib.PCM.Product.fst(37,27-37,73)
         (or
          label_1
          ;; def=FStar.PCM.fst(24,61-24,77); use=Pulse.Lib.PCM.Product.fst(37,27-37,73)
          (iff
           (let
             ((@lb6
               (FStar.Pervasives.Native.Mktuple2
                (U_max uu___323 uu___324)
                (U_max uu___323 uu___324)
                (FStar.Pervasives.Native.tuple2 uu___323 uu___324 @x0 @x1)
                (FStar.Pervasives.Native.tuple2 uu___323 uu___324 @x0 @x1)
                @x4
                @x5)))
            ;; def=Pulse.Lib.PCM.Product.fst(37,27-37,73); use=Pulse.Lib.PCM.Product.fst(37,27-37,73)
            (and
             ;; def=Pulse.Lib.PCM.Product.fst(37,27-37,48); use=Pulse.Lib.PCM.Product.fst(37,27-37,48)
             (Valid
              ;; def=Pulse.Lib.PCM.Product.fst(37,27-37,48); use=Pulse.Lib.PCM.Product.fst(37,27-37,48)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___323) @x0)
                 (FStar.PCM.__proj__Mkpcm__item__p uu___323 @x0 @x2))
                (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb6)))
               (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb6))))
             ;; def=Pulse.Lib.PCM.Product.fst(37,52-37,73); use=Pulse.Lib.PCM.Product.fst(37,52-37,73)
             (Valid
              ;; def=Pulse.Lib.PCM.Product.fst(37,52-37,73); use=Pulse.Lib.PCM.Product.fst(37,52-37,73)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___324) @x1)
                 (FStar.PCM.__proj__Mkpcm__item__p uu___324 @x1 @x3))
                (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb6)))
               (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb6))))))
           (let
             ((@lb6
               (FStar.Pervasives.Native.Mktuple2
                (U_max uu___323 uu___324)
                (U_max uu___323 uu___324)
                (FStar.Pervasives.Native.tuple2 uu___323 uu___324 @x0 @x1)
                (FStar.Pervasives.Native.tuple2 uu___323 uu___324 @x0 @x1)
                @x5
                @x4)))
            ;; def=Pulse.Lib.PCM.Product.fst(37,27-37,73); use=Pulse.Lib.PCM.Product.fst(37,27-37,73)
            (and
             ;; def=Pulse.Lib.PCM.Product.fst(37,27-37,48); use=Pulse.Lib.PCM.Product.fst(37,27-37,48)
             (Valid
              ;; def=Pulse.Lib.PCM.Product.fst(37,27-37,48); use=Pulse.Lib.PCM.Product.fst(37,27-37,48)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___323) @x0)
                 (FStar.PCM.__proj__Mkpcm__item__p uu___323 @x0 @x2))
                (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb6)))
               (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb6))))
             ;; def=Pulse.Lib.PCM.Product.fst(37,52-37,73); use=Pulse.Lib.PCM.Product.fst(37,52-37,73)
             (Valid
              ;; def=Pulse.Lib.PCM.Product.fst(37,52-37,73); use=Pulse.Lib.PCM.Product.fst(37,52-37,73)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___324) @x1)
                 (FStar.PCM.__proj__Mkpcm__item__p uu___324 @x1 @x3))
                (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb6)))
               (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb6)))))))))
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

; QUERY ID: (Pulse.Lib.PCM.Product.composable, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Pulse.Lib.PCM.Product.composable (Universe Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.PCM.Product.composable@tok (Universe Universe) Term)
(declare-fun Tm_abs_4aa1857b252100df332bf23531454890 (Universe Universe Term Term Term Term) Term)
; pa: pcm a -> pb: pcm b -> symrel (a & b)
(declare-fun Tm_arrow_0c0b30f5676c78334a2825d1e72556a3 (Universe Universe) Term)
; _: a & b -> _: a & b -> prop
(declare-fun Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d (Universe Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Product.composable; Namespace Pulse.Lib.PCM.Product
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_639252f0b9a6d03527ef4ca319f12cc0))
  :named @kick_partial_app_639252f0b9a6d03527ef4ca319f12cc0))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Product.composable; Namespace Pulse.Lib.PCM.Product
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_7e22e15914b9be5bc81aa6f100227173))
  :named @kick_partial_app_7e22e15914b9be5bc81aa6f100227173))
; interpretation_Tm_arrow_0c0b30f5676c78334a2825d1e72556a3
;;; Fact-ids: Name Pulse.Lib.PCM.Product.composable; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(36,22-36,66); use=Pulse.Lib.PCM.Product.fst(36,22-36,66)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0c0b30f5676c78334a2825d1e72556a3 @u1 @u2))
     (and
      ;; def=Pulse.Lib.PCM.Product.fst(36,22-36,66); use=Pulse.Lib.PCM.Product.fst(36,22-36,66)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.PCM.pcm @u1 @x3))
          (HasType @x6 (FStar.PCM.pcm @u2 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)
          (FStar.PCM.symrel (U_max @u2 @u1) (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_0c0b30f5676c78334a2825d1e72556a3.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.Product.fst(36,22-36,66); use=Pulse.Lib.PCM.Product.fst(36,22-36,66)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_0c0b30f5676c78334a2825d1e72556a3.2))
      ;; def=Pulse.Lib.PCM.Product.fst(36,22-36,66); use=Pulse.Lib.PCM.Product.fst(36,22-36,66)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_0c0b30f5676c78334a2825d1e72556a3.3))
      ;; def=Pulse.Lib.PCM.Product.fst(36,22-36,66); use=Pulse.Lib.PCM.Product.fst(36,22-36,66)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.PCM.pcm @u1 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_0c0b30f5676c78334a2825d1e72556a3.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0c0b30f5676c78334a2825d1e72556a3 @u1 @u2)))
    :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_0c0b30f5676c78334a2825d1e72556a3))
  :named Pulse.Lib.PCM.Product_interpretation_Tm_arrow_0c0b30f5676c78334a2825d1e72556a3))
; interpretation_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d
;;; Fact-ids: Name Pulse.Lib.PCM.Product.composable; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(36,59-36,66); use=Pulse.Lib.PCM.Product.fst(36,59-36,66)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d @u1 @u2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.PCM.Product.fst(36,59-36,66); use=Pulse.Lib.PCM.Product.fst(36,59-36,66)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
          (HasType @x6 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.Product.fst(36,59-36,66); use=Pulse.Lib.PCM.Product.fst(36,59-36,66)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
         (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d @u1 @u2 @x3 @x4)))
    :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d))
  :named Pulse.Lib.PCM.Product_interpretation_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d))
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
; Equation for Pulse.Lib.PCM.Product.composable
;;; Fact-ids: Name Pulse.Lib.PCM.Product.composable; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(36,4-36,14); use=Pulse.Lib.PCM.Product.fst(36,4-36,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.PCM.Product.composable @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_abs_4aa1857b252100df332bf23531454890 @u0 @u1 @x2 @x3 @x4 @x5))
    :pattern ((Pulse.Lib.PCM.Product.composable @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_Pulse.Lib.PCM.Product.composable))
  :named equation_Pulse.Lib.PCM.Product.composable))
; function token typing
;;; Fact-ids: Name Pulse.Lib.PCM.Product.composable; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(36,4-36,14); use=Pulse.Lib.PCM.Product.fst(36,4-36,14)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Lib.PCM.Product.composable@tok @u0 @u1)
     (Tm_arrow_0c0b30f5676c78334a2825d1e72556a3 @u0 @u1))
    :pattern ((Pulse.Lib.PCM.Product.composable@tok @u0 @u1))
    :qid function_token_typing_Pulse.Lib.PCM.Product.composable))
  :named function_token_typing_Pulse.Lib.PCM.Product.composable))
; interpretation_Tm_abs_4aa1857b252100df332bf23531454890
;;; Fact-ids: Name Pulse.Lib.PCM.Product.composable; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(37,27-37,73); use=Pulse.Lib.PCM.Product.fst(37,27-37,73)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_4aa1857b252100df332bf23531454890 @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1)
     (let
       ((@lb8
         (FStar.Pervasives.Native.Mktuple2
          (U_max @u3 @u2)
          (U_max @u3 @u2)
          (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
          (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
          @x0
          @x1)))
      (Prims.l_and
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x4)
          (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x6))
         (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_1 @lb8)))
        (FStar.Pervasives.Native.Mktuple2_@_1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb8)))
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u3) @x5)
          (FStar.PCM.__proj__Mkpcm__item__p @u3 @x5 @x7))
         (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_1 @lb8)))
        (FStar.Pervasives.Native.Mktuple2_@_2 (FStar.Pervasives.Native.Mktuple2_@_2 @lb8))))))
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_4aa1857b252100df332bf23531454890 @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1))
    :qid interpretation_Tm_abs_4aa1857b252100df332bf23531454890))
  :named interpretation_Tm_abs_4aa1857b252100df332bf23531454890))
; kinding_Tm_arrow_0c0b30f5676c78334a2825d1e72556a3
;;; Fact-ids: Name Pulse.Lib.PCM.Product.composable; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(36,22-36,66); use=Pulse.Lib.PCM.Product.fst(36,22-36,66)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_0c0b30f5676c78334a2825d1e72556a3 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_0c0b30f5676c78334a2825d1e72556a3 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_0c0b30f5676c78334a2825d1e72556a3))
  :named kinding_Tm_arrow_0c0b30f5676c78334a2825d1e72556a3))
; kinding_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d
;;; Fact-ids: Name Pulse.Lib.PCM.Product.composable; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(36,59-36,66); use=Pulse.Lib.PCM.Product.fst(36,59-36,66)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d))
  :named kinding_Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.Product.composable; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(36,4-36,14); use=Pulse.Lib.PCM.Product.fst(36,4-36,14)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=Pulse.Lib.PCM.Product.fst(36,4-36,14); use=Pulse.Lib.PCM.Product.fst(36,4-36,14)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.composable@tok @u0 @u1) @x2) @x3) @x4)
        @x5)
       (Pulse.Lib.PCM.Product.composable @u0 @u1 @x2 @x3 @x4 @x5))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.composable@tok @u0 @u1) @x2) @x3) @x4)
         @x5))
      :pattern ((Pulse.Lib.PCM.Product.composable @u0 @u1 @x2 @x3 @x4 @x5))
      :qid token_correspondence_Pulse.Lib.PCM.Product.composable.1))
    :pattern ((Pulse.Lib.PCM.Product.composable@tok @u0 @u1))
    :qid token_correspondence_Pulse.Lib.PCM.Product.composable))
  :named token_correspondence_Pulse.Lib.PCM.Product.composable))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Product.composable; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(36,4-36,14); use=Pulse.Lib.PCM.Product.fst(36,4-36,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.PCM.pcm @u0 @x2))
      (HasType @x5 (FStar.PCM.pcm @u1 @x3)))
     (HasType
      (Pulse.Lib.PCM.Product.composable @u0 @u1 @x2 @x3 @x4 @x5)
      (FStar.PCM.symrel (U_max @u1 @u0) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
    :pattern ((Pulse.Lib.PCM.Product.composable @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Lib.PCM.Product.composable))
  :named typing_Pulse.Lib.PCM.Product.composable))
; typing_Tm_abs_4aa1857b252100df332bf23531454890
;;; Fact-ids: Name Pulse.Lib.PCM.Product.composable; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(37,27-37,73); use=Pulse.Lib.PCM.Product.fst(37,27-37,73)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_4aa1857b252100df332bf23531454890 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_d93d85e17f8bc096019b075ea2ee6a8d @u0 @u1 @x2 @x3))
    :pattern ((Tm_abs_4aa1857b252100df332bf23531454890 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_4aa1857b252100df332bf23531454890))
  :named typing_Tm_abs_4aa1857b252100df332bf23531454890))
(push) ;; push{1
; universe local constant
(declare-fun uu___158 () Universe)
; universe local constant
(declare-fun uu___159 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.PCM.Product.composable @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.composable@tok @u0 @u1) @x2) @x3) @x4)
      @x5))
    :pattern ((Pulse.Lib.PCM.Product.composable @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_619b27cfba02510040bb2c63716e0721))
  :named @kick_partial_app_619b27cfba02510040bb2c63716e0721))
(declare-fun
 Tm_refine_6ed57e091bed1d575614c23e94805825
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(39,53-39,90); use=Pulse.Lib.PCM.Product.fst(39,53-39,90)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_6ed57e091bed1d575614c23e94805825 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_6ed57e091bed1d575614c23e94805825 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_6ed57e091bed1d575614c23e94805825))
  :named refinement_kinding_Tm_refine_6ed57e091bed1d575614c23e94805825))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(39,53-39,90); use=Pulse.Lib.PCM.Product.fst(39,53-39,90)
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
     (HasTypeFuel @u0 @x1 (Tm_refine_6ed57e091bed1d575614c23e94805825 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
      ;; def=Pulse.Lib.PCM.Product.fst(39,65-39,87); use=Pulse.Lib.PCM.Product.fst(39,65-39,87)
      (Valid
       ;; def=Pulse.Lib.PCM.Product.fst(39,65-39,87); use=Pulse.Lib.PCM.Product.fst(39,65-39,87)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.composable@tok @u2 @u3) @x4) @x5) @x6)
          @x7)
         @x8)
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6ed57e091bed1d575614c23e94805825 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_6ed57e091bed1d575614c23e94805825))
  :named refinement_interpretation_Tm_refine_6ed57e091bed1d575614c23e94805825))
; haseq for Tm_refine_6ed57e091bed1d575614c23e94805825
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(39,53-39,90); use=Pulse.Lib.PCM.Product.fst(39,53-39,90)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_6ed57e091bed1d575614c23e94805825 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_6ed57e091bed1d575614c23e94805825 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_6ed57e091bed1d575614c23e94805825))
  :named haseqTm_refine_6ed57e091bed1d575614c23e94805825))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_826e16ef077b7eadbe90423b510f0d08))
  :named @kick_partial_app_826e16ef077b7eadbe90423b510f0d08))

(declare-fun Tm_refine_a89b354679615ae79e0a96efdf94d750 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=Pulse.Lib.PCM.Product.fst(41,7-41,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_a89b354679615ae79e0a96efdf94d750 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_a89b354679615ae79e0a96efdf94d750 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a89b354679615ae79e0a96efdf94d750))
  :named refinement_kinding_Tm_refine_a89b354679615ae79e0a96efdf94d750))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=Pulse.Lib.PCM.Product.fst(41,7-41,9)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a89b354679615ae79e0a96efdf94d750 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.PCM.Product.fst(41,7-41,9)
      (Valid
       ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.PCM.Product.fst(41,7-41,9)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x4)
          (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
         (FStar.Pervasives.Native.fst @u2 @u3 @x4 @x6 @x7))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a89b354679615ae79e0a96efdf94d750 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_a89b354679615ae79e0a96efdf94d750))
  :named refinement_interpretation_Tm_refine_a89b354679615ae79e0a96efdf94d750))
; haseq for Tm_refine_a89b354679615ae79e0a96efdf94d750
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=Pulse.Lib.PCM.Product.fst(41,7-41,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a89b354679615ae79e0a96efdf94d750 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_a89b354679615ae79e0a96efdf94d750 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_a89b354679615ae79e0a96efdf94d750))
  :named haseqTm_refine_a89b354679615ae79e0a96efdf94d750))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_8f6922b240880e9db98e60d6b67c4096))
  :named @kick_partial_app_8f6922b240880e9db98e60d6b67c4096))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_42c98a8a5b966ca9156efd831b4fb476))
  :named @kick_partial_app_42c98a8a5b966ca9156efd831b4fb476))
; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (pa: FStar.PCM.pcm a)
;   (pb: FStar.PCM.pcm b)
;   (p1: a & b)
;   (p2: (a & b){Pulse.Lib.PCM.Product.composable pa pb p1 p2}).
;   (* - Could not prove post-condition *)
;   pa.p.composable (FStar.Pervasives.Native.fst p1) (FStar.Pervasives.Native.fst p2) /\
;   (forall (return_val: y: a{pa.p.composable (FStar.Pervasives.Native.fst p1) y}).
;       return_val == FStar.Pervasives.Native.fst p2 ==>
;       (forall (any_result: a).
;           pa.p.op (FStar.Pervasives.Native.fst p1) (FStar.Pervasives.Native.fst p2) == any_result ==>
;           pb.p.composable (FStar.Pervasives.Native.snd p1) (FStar.Pervasives.Native.snd p2)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op’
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
       (HasType @x0 (Tm_type uu___158))
       (HasType @x1 (Tm_type uu___159))
       (HasType @x2 (FStar.PCM.pcm uu___158 @x0))
       (HasType @x3 (FStar.PCM.pcm uu___159 @x1))
       (HasType @x4 (FStar.Pervasives.Native.tuple2 uu___158 uu___159 @x0 @x1))
       (HasType
        @x5
        (Tm_refine_6ed57e091bed1d575614c23e94805825 uu___158 uu___159 @x0 @x1 @x2 @x3 @x4)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(41,2-41,28)
      (and
       ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.PCM.Product.fst(41,20-41,28)
       (or
        label_1
        ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.PCM.Product.fst(41,20-41,28)
        (Valid
         ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.PCM.Product.fst(41,20-41,28)
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___158) @x0)
            (FStar.PCM.__proj__Mkpcm__item__p uu___158 @x0 @x2))
           (FStar.Pervasives.Native.fst uu___158 uu___159 @x0 @x1 @x4))
          (FStar.Pervasives.Native.fst uu___158 uu___159 @x0 @x1 @x5))))
       ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(41,2-41,28)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType
            @x6
            (Tm_refine_a89b354679615ae79e0a96efdf94d750 uu___158 uu___159 @x0 @x2 @x1 @x4))
           ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(41,2-41,28)
           (= @x6 (FStar.Pervasives.Native.fst uu___158 uu___159 @x0 @x1 @x5)))
          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(41,2-41,28)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 @x0)
              ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=Pulse.Lib.PCM.Product.fst(41,2-41,28)
              (=
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___158) @x0)
                  (FStar.PCM.__proj__Mkpcm__item__p uu___158 @x0 @x2))
                 (FStar.Pervasives.Native.fst uu___158 uu___159 @x0 @x1 @x4))
                (FStar.Pervasives.Native.fst uu___158 uu___159 @x0 @x1 @x5))
               @x7))
             ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.PCM.Product.fst(42,20-42,28)
             (or
              label_2
              ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.PCM.Product.fst(41,2-41,28)
              (Valid
               ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.PCM.Product.fst(41,2-41,28)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___159) @x1)
                  (FStar.PCM.__proj__Mkpcm__item__p uu___159 @x1 @x3))
                 (FStar.Pervasives.Native.snd uu___158 uu___159 @x0 @x1 @x4))
                (FStar.Pervasives.Native.snd uu___158 uu___159 @x0 @x1 @x5)))))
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

; QUERY ID: (Pulse.Lib.PCM.Product.op, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.Product.op (Universe Universe Term Term Term Term Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun
 Tm_refine_6ed57e091bed1d575614c23e94805825
 (Universe Universe Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Product.op; Namespace Pulse.Lib.PCM.Product
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_ce786024b252a596ba01bd9efc9d227e))
  :named @kick_partial_app_ce786024b252a596ba01bd9efc9d227e))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Product.op; Namespace Pulse.Lib.PCM.Product
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_f3d87bc21c526b9d4ac5c5e997acdbcd))
  :named @kick_partial_app_f3d87bc21c526b9d4ac5c5e997acdbcd))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Product.op; Namespace Pulse.Lib.PCM.Product
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.PCM.Product.composable @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.composable@tok @u0 @u1) @x2) @x3) @x4)
      @x5))
    :pattern ((Pulse.Lib.PCM.Product.composable @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_fa15df28c5b16341f2954adf4aeb49c8))
  :named @kick_partial_app_fa15df28c5b16341f2954adf4aeb49c8))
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
; Equation for Pulse.Lib.PCM.Product.op
;;; Fact-ids: Name Pulse.Lib.PCM.Product.op; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(39,4-39,6); use=Pulse.Lib.PCM.Product.fst(39,4-39,6)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (Pulse.Lib.PCM.Product.op @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (FStar.Pervasives.Native.Mktuple2
      @u0
      @u1
      @x2
      @x3
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x2)
         (FStar.PCM.__proj__Mkpcm__item__p @u0 @x2 @x4))
        (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x6))
       (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x7))
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u1) @x3)
         (FStar.PCM.__proj__Mkpcm__item__p @u1 @x3 @x5))
        (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x6))
       (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x7))))
    :pattern ((Pulse.Lib.PCM.Product.op @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_Pulse.Lib.PCM.Product.op))
  :named equation_Pulse.Lib.PCM.Product.op))
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; haseq for Tm_refine_6ed57e091bed1d575614c23e94805825
;;; Fact-ids: Name Pulse.Lib.PCM.Product.op; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(39,53-39,90); use=Pulse.Lib.PCM.Product.fst(39,53-39,90)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_6ed57e091bed1d575614c23e94805825 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_6ed57e091bed1d575614c23e94805825 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_6ed57e091bed1d575614c23e94805825))
  :named haseqTm_refine_6ed57e091bed1d575614c23e94805825))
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
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Product.op; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(39,53-39,90); use=Pulse.Lib.PCM.Product.fst(39,53-39,90)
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
     (HasTypeFuel @u0 @x1 (Tm_refine_6ed57e091bed1d575614c23e94805825 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
      ;; def=Pulse.Lib.PCM.Product.fst(39,65-39,87); use=Pulse.Lib.PCM.Product.fst(39,65-39,87)
      (Valid
       ;; def=Pulse.Lib.PCM.Product.fst(39,65-39,87); use=Pulse.Lib.PCM.Product.fst(39,65-39,87)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.composable@tok @u2 @u3) @x4) @x5) @x6)
          @x7)
         @x8)
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6ed57e091bed1d575614c23e94805825 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_6ed57e091bed1d575614c23e94805825))
  :named refinement_interpretation_Tm_refine_6ed57e091bed1d575614c23e94805825))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Product.op; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(39,53-39,90); use=Pulse.Lib.PCM.Product.fst(39,53-39,90)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_6ed57e091bed1d575614c23e94805825 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_6ed57e091bed1d575614c23e94805825 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_6ed57e091bed1d575614c23e94805825))
  :named refinement_kinding_Tm_refine_6ed57e091bed1d575614c23e94805825))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Product.op; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(39,4-39,6); use=Pulse.Lib.PCM.Product.fst(39,4-39,6)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.PCM.pcm @u0 @x2))
      (HasType @x5 (FStar.PCM.pcm @u1 @x3))
      (HasType @x6 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
      (HasType @x7 (Tm_refine_6ed57e091bed1d575614c23e94805825 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (HasType
      (Pulse.Lib.PCM.Product.op @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((Pulse.Lib.PCM.Product.op @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_Pulse.Lib.PCM.Product.op))
  :named typing_Pulse.Lib.PCM.Product.op))
(push) ;; push{1
; universe local constant
(declare-fun uu___204 () Universe)
; universe local constant
(declare-fun uu___205 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.PCM.Product.composable @u0 @u1 @x2 @x3 @x4 @x5)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.composable@tok @u0 @u1) @x2) @x3) @x4)
      @x5))
    :pattern ((Pulse.Lib.PCM.Product.composable @u0 @u1 @x2 @x3 @x4 @x5))
    :qid @kick_partial_app_dc89feeae4677e76667cccc343496c72))
  :named @kick_partial_app_dc89feeae4677e76667cccc343496c72))

(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(45,4-45,44); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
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

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_1ad8dc6b21a40c3c052ad9c47f6ea926))
  :named @kick_partial_app_1ad8dc6b21a40c3c052ad9c47f6ea926))

(declare-fun Tm_refine_a89b354679615ae79e0a96efdf94d750 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_a89b354679615ae79e0a96efdf94d750 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_a89b354679615ae79e0a96efdf94d750 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a89b354679615ae79e0a96efdf94d750))
  :named refinement_kinding_Tm_refine_a89b354679615ae79e0a96efdf94d750))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a89b354679615ae79e0a96efdf94d750 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
      (Valid
       ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x4)
          (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
         (FStar.Pervasives.Native.fst @u2 @u3 @x4 @x6 @x7))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a89b354679615ae79e0a96efdf94d750 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_a89b354679615ae79e0a96efdf94d750))
  :named refinement_interpretation_Tm_refine_a89b354679615ae79e0a96efdf94d750))
; haseq for Tm_refine_a89b354679615ae79e0a96efdf94d750
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a89b354679615ae79e0a96efdf94d750 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_a89b354679615ae79e0a96efdf94d750 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_a89b354679615ae79e0a96efdf94d750))
  :named haseqTm_refine_a89b354679615ae79e0a96efdf94d750))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_f50d5faab6dce11bb16fe2cba6674942))
  :named @kick_partial_app_f50d5faab6dce11bb16fe2cba6674942))

(declare-fun Tm_refine_c3d844136dcb1b4414950d1b645d5164 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_c3d844136dcb1b4414950d1b645d5164 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_c3d844136dcb1b4414950d1b645d5164 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c3d844136dcb1b4414950d1b645d5164))
  :named refinement_kinding_Tm_refine_c3d844136dcb1b4414950d1b645d5164))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c3d844136dcb1b4414950d1b645d5164 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
      (Valid
       ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x4)
          (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x5))
         (FStar.Pervasives.Native.snd @u3 @u2 @x6 @x4 @x7))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c3d844136dcb1b4414950d1b645d5164 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_c3d844136dcb1b4414950d1b645d5164))
  :named refinement_interpretation_Tm_refine_c3d844136dcb1b4414950d1b645d5164))
; haseq for Tm_refine_c3d844136dcb1b4414950d1b645d5164
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c3d844136dcb1b4414950d1b645d5164 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_c3d844136dcb1b4414950d1b645d5164 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_c3d844136dcb1b4414950d1b645d5164))
  :named haseqTm_refine_c3d844136dcb1b4414950d1b645d5164))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_113172682a0caf096e33420daf448625))
  :named @kick_partial_app_113172682a0caf096e33420daf448625))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_836e795011a2ca3c584d92cd8d50d728))
  :named @kick_partial_app_836e795011a2ca3c584d92cd8d50d728))

; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (pa: FStar.PCM.pcm a)
;   (pb: FStar.PCM.pcm b)
;   (p1: a & b)
;   (p2: (a & b){Pulse.Lib.PCM.Product.composable pa pb p1 p2}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *) Pulse.Lib.PCM.Product.composable pa pb p2 p1) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.PCM.Product.op pa pb p1 p2 == Pulse.Lib.PCM.Product.op pa pb p2 p1 ==>
;           p pure_result) ==>
;       pa.p.composable (FStar.Pervasives.Native.fst p1) (FStar.Pervasives.Native.fst p2) /\
;       (forall (return_val: y: a{pa.p.composable (FStar.Pervasives.Native.fst p1) y}).
;           return_val == FStar.Pervasives.Native.fst p2 ==>
;           (forall (pure_result: Prims.unit).
;               pa.p.op (FStar.Pervasives.Native.fst p1) (FStar.Pervasives.Native.fst p2) ==
;               pa.p.op (FStar.Pervasives.Native.fst p2) (FStar.Pervasives.Native.fst p1) ==>
;               pb.p.composable (FStar.Pervasives.Native.snd p1) (FStar.Pervasives.Native.snd p2) /\
;               (forall (return_val: y: b{pb.p.composable (FStar.Pervasives.Native.snd p1) y}).
;                   return_val == FStar.Pervasives.Native.snd p2 ==>
;                   (forall (pure_result: Prims.unit).
;                       pb.p.op (FStar.Pervasives.Native.snd p1) (FStar.Pervasives.Native.snd p2) ==
;                       pb.p.op (FStar.Pervasives.Native.snd p2) (FStar.Pervasives.Native.snd p1) ==>
;                       p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let comm’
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
       (HasType @x0 (Tm_type uu___204))
       (HasType @x1 (Tm_type uu___205))
       (HasType @x2 (FStar.PCM.pcm uu___204 @x0))
       (HasType @x3 (FStar.PCM.pcm uu___205 @x1))
       (HasType @x4 (FStar.Pervasives.Native.tuple2 uu___204 uu___205 @x0 @x1))
       (HasType
        @x5
        (Tm_refine_6ed57e091bed1d575614c23e94805825 uu___204 uu___205 @x0 @x1 @x2 @x3 @x4)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.PCM.Product.fst(46,2-47,27); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
       (forall ((@x6 Term))
        (! (implies
          (HasType @x6 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Pulse.Lib.PCM.Product.fst(39,65-39,87); use=Pulse.Lib.PCM.Product.fst(45,41-45,43)
          (or
           label_1
           ;; def=Pulse.Lib.PCM.Product.fst(39,65-39,87); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
           (Valid
            ;; def=Pulse.Lib.PCM.Product.fst(39,65-39,87); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.composable@tok uu___204 uu___205) @x0) @x1)
                @x2)
               @x3)
              @x5)
             @x4))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
           (forall ((@x7 Term))
            (! (implies
              (and
               (or label_2 (HasType @x7 Prims.unit))
               ;; def=Pulse.Lib.PCM.Product.fst(45,10-45,44); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
               (or
                label_3
                ;; def=Pulse.Lib.PCM.Product.fst(45,10-45,44); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
                (=
                 (Pulse.Lib.PCM.Product.op uu___204 uu___205 @x0 @x1 @x2 @x3 @x4 @x5)
                 (Pulse.Lib.PCM.Product.op uu___204 uu___205 @x0 @x1 @x2 @x3 @x5 @x4))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
               (ApplyTT @x6 @x7)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
                (ApplyTT @x6 @x7)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
          (and
           ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(46,19-46,27)
           (or
            label_4
            ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(46,19-46,27)
            (Valid
             ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(46,19-46,27)
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___204) @x0)
                (FStar.PCM.__proj__Mkpcm__item__p uu___204 @x0 @x2))
               (FStar.Pervasives.Native.fst uu___204 uu___205 @x0 @x1 @x4))
              (FStar.Pervasives.Native.fst uu___204 uu___205 @x0 @x1 @x5))))
           ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType
                @x7
                (Tm_refine_a89b354679615ae79e0a96efdf94d750 uu___204 uu___205 @x0 @x2 @x1 @x4))
               ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
               (= @x7 (FStar.Pervasives.Native.fst uu___204 uu___205 @x0 @x1 @x5)))
              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 Prims.unit)
                  ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
                  (=
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___204) @x0)
                      (FStar.PCM.__proj__Mkpcm__item__p uu___204 @x0 @x2))
                     (FStar.Pervasives.Native.fst uu___204 uu___205 @x0 @x1 @x4))
                    (FStar.Pervasives.Native.fst uu___204 uu___205 @x0 @x1 @x5))
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___204) @x0)
                      (FStar.PCM.__proj__Mkpcm__item__p uu___204 @x0 @x2))
                     (FStar.Pervasives.Native.fst uu___204 uu___205 @x0 @x1 @x5))
                    (FStar.Pervasives.Native.fst uu___204 uu___205 @x0 @x1 @x4))))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
                 (and
                  ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(47,19-47,27)
                  (or
                   label_5
                   ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(47,19-47,27)
                   (Valid
                    ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(47,19-47,27)
                    (ApplyTT
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok uu___205) @x1)
                       (FStar.PCM.__proj__Mkpcm__item__p uu___205 @x1 @x3))
                      (FStar.Pervasives.Native.snd uu___204 uu___205 @x0 @x1 @x4))
                     (FStar.Pervasives.Native.snd uu___204 uu___205 @x0 @x1 @x5))))
                  ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
                  (forall ((@x9 Term))
                   (! (implies
                     (and
                      (HasType
                       @x9
                       (Tm_refine_c3d844136dcb1b4414950d1b645d5164 uu___205 uu___204 @x1 @x3 @x0 @x4))
                      ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
                      (= @x9 (FStar.Pervasives.Native.snd uu___204 uu___205 @x0 @x1 @x5)))
                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 Prims.unit)
                         ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
                         (=
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___205) @x1)
                             (FStar.PCM.__proj__Mkpcm__item__p uu___205 @x1 @x3))
                            (FStar.Pervasives.Native.snd uu___204 uu___205 @x0 @x1 @x4))
                           (FStar.Pervasives.Native.snd uu___204 uu___205 @x0 @x1 @x5))
                          (ApplyTT
                           (ApplyTT
                            (ApplyTT
                             (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok uu___205) @x1)
                             (FStar.PCM.__proj__Mkpcm__item__p uu___205 @x1 @x3))
                            (FStar.Pervasives.Native.snd uu___204 uu___205 @x0 @x1 @x5))
                           (FStar.Pervasives.Native.snd uu___204 uu___205 @x0 @x1 @x4))))
                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
                        (Valid
                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(46,2-47,27)
                         (ApplyTT @x6 @x10)))
                       :qid @query.7)))
                    :qid @query.6))))
                :qid @query.5)))
             :qid @query.4))))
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

; QUERY ID: (Pulse.Lib.PCM.Product.comm, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun
 FStar.Pervasives.Native.Mktuple3
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@2 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_1 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_2 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_3 (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Native.Mktuple3_@_c (Term) Term)
(declare-fun Pulse.Lib.PCM.Product.op@tok (Universe Universe) Term)
; pa: pcm a -> pb: pcm b -> p1: a & b -> p2: (a & b){composable pa pb p1 p2} -> a & b
(declare-fun Tm_arrow_4d9a4c838931f9eefddc98733b503737 (Universe Universe) Term)
; interpretation_Tm_arrow_4d9a4c838931f9eefddc98733b503737
;;; Fact-ids: Name Pulse.Lib.PCM.Product.op; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(39,14-40,9); use=Pulse.Lib.PCM.Product.fst(39,14-40,9)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4d9a4c838931f9eefddc98733b503737 @u1 @u2))
     (and
      ;; def=Pulse.Lib.PCM.Product.fst(39,14-40,9); use=Pulse.Lib.PCM.Product.fst(39,14-40,9)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term) (@x8 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.PCM.pcm @u1 @x3))
          (HasType @x6 (FStar.PCM.pcm @u2 @x4))
          (HasType @x7 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
          (HasType @x8 (Tm_refine_6ed57e091bed1d575614c23e94805825 @u1 @u2 @x3 @x4 @x5 @x6 @x7)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8)
          (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
        :pattern
         ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7) @x8))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_4d9a4c838931f9eefddc98733b503737.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.PCM.Product.fst(39,14-40,9); use=Pulse.Lib.PCM.Product.fst(39,14-40,9)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_4d9a4c838931f9eefddc98733b503737.2))
      ;; def=Pulse.Lib.PCM.Product.fst(39,14-40,9); use=Pulse.Lib.PCM.Product.fst(39,14-40,9)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_4d9a4c838931f9eefddc98733b503737.3))
      ;; def=Pulse.Lib.PCM.Product.fst(39,14-40,9); use=Pulse.Lib.PCM.Product.fst(39,14-40,9)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.PCM.pcm @u1 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_4d9a4c838931f9eefddc98733b503737.4))
      ;; def=Pulse.Lib.PCM.Product.fst(39,14-40,9); use=Pulse.Lib.PCM.Product.fst(39,14-40,9)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.PCM.pcm @u1 @x3))
          (HasType @x6 (FStar.PCM.pcm @u2 @x4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_4d9a4c838931f9eefddc98733b503737.5))
      ;; def=Pulse.Lib.PCM.Product.fst(39,14-40,9); use=Pulse.Lib.PCM.Product.fst(39,14-40,9)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.PCM.pcm @u1 @x3))
          (HasType @x6 (FStar.PCM.pcm @u2 @x4))
          (HasType @x7 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x6) @x7))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_4d9a4c838931f9eefddc98733b503737.6))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4d9a4c838931f9eefddc98733b503737 @u1 @u2)))
    :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_4d9a4c838931f9eefddc98733b503737))
  :named Pulse.Lib.PCM.Product_interpretation_Tm_arrow_4d9a4c838931f9eefddc98733b503737))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (= 153 (Term_constr_id (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid constructor_distinct_FStar.Pervasives.Native.Mktuple3))
  :named constructor_distinct_FStar.Pervasives.Native.Mktuple3))
; function token typing
;;; Fact-ids: Name Pulse.Lib.PCM.Product.op; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(39,4-39,6); use=Pulse.Lib.PCM.Product.fst(39,4-39,6)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Lib.PCM.Product.op@tok @u0 @u1)
     (Tm_arrow_4d9a4c838931f9eefddc98733b503737 @u0 @u1))
    :pattern ((Pulse.Lib.PCM.Product.op@tok @u0 @u1))
    :qid function_token_typing_Pulse.Lib.PCM.Product.op))
  :named function_token_typing_Pulse.Lib.PCM.Product.op))
; kinding_Tm_arrow_4d9a4c838931f9eefddc98733b503737
;;; Fact-ids: Name Pulse.Lib.PCM.Product.op; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(39,14-40,9); use=Pulse.Lib.PCM.Product.fst(39,14-40,9)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_4d9a4c838931f9eefddc98733b503737 @u0 @u1)
     (Tm_type (U_max (U_succ @u1) (U_succ @u0))))
    :pattern
     ((HasType
       (Tm_arrow_4d9a4c838931f9eefddc98733b503737 @u0 @u1)
       (Tm_type (U_max (U_succ @u1) (U_succ @u0)))))
    :qid kinding_Tm_arrow_4d9a4c838931f9eefddc98733b503737))
  :named kinding_Tm_arrow_4d9a4c838931f9eefddc98733b503737))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@0
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u0)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u1)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @u2)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_1
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x6)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_2
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x7)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_2))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_3
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x8)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_3))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_a
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x3)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_b
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x4)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,25-60,33); use=FStar.Pervasives.Native.fst(60,25-60,33)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (FStar.Pervasives.Native.Mktuple3_@_c
      (FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     @x5)
    :pattern ((FStar.Pervasives.Native.Mktuple3 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
  :named projection_inverse_FStar.Pervasives.Native.Mktuple3_@_c))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.PCM.Product.op; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(39,4-39,6); use=Pulse.Lib.PCM.Product.fst(39,4-39,6)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=Pulse.Lib.PCM.Product.fst(39,4-39,6); use=Pulse.Lib.PCM.Product.fst(39,4-39,6)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
     (! (=
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.op@tok @u0 @u1) @x2) @x3) @x4)
          @x5)
         @x6)
        @x7)
       (Pulse.Lib.PCM.Product.op @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
      :pattern
       ((ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.op@tok @u0 @u1) @x2) @x3) @x4)
           @x5)
          @x6)
         @x7))
      :pattern ((Pulse.Lib.PCM.Product.op @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
      :qid token_correspondence_Pulse.Lib.PCM.Product.op.1))
    :pattern ((Pulse.Lib.PCM.Product.op@tok @u0 @u1))
    :qid token_correspondence_Pulse.Lib.PCM.Product.op))
  :named token_correspondence_Pulse.Lib.PCM.Product.op))
(push) ;; push{1
; universe local constant
(declare-fun uu___2617 () Universe)
; universe local constant
(declare-fun uu___2618 () Universe)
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
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (Pulse.Lib.PCM.Product.op @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.op@tok @u0 @u1) @x2) @x3) @x4) @x5)
       @x6)
      @x7))
    :pattern ((Pulse.Lib.PCM.Product.op @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_9918cfe9716f50aae6edcdaf45eafeef))
  :named @kick_partial_app_9918cfe9716f50aae6edcdaf45eafeef))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_be81a5590e6a0e21962d2b200826369f))
  :named @kick_partial_app_be81a5590e6a0e21962d2b200826369f))
(declare-fun
 Tm_refine_5b26b1a5e89bba21256d00ba460fe89b
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_5b26b1a5e89bba21256d00ba460fe89b @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_5b26b1a5e89bba21256d00ba460fe89b @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_5b26b1a5e89bba21256d00ba460fe89b))
  :named refinement_kinding_Tm_refine_5b26b1a5e89bba21256d00ba460fe89b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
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
     (HasTypeFuel @u0 @x1 (Tm_refine_5b26b1a5e89bba21256d00ba460fe89b @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
      ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
      (Valid
       ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok (U_max @u2 @u3))
           (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
          (FStar.PCM.Mkpcm_
           (U_max @u2 @u3)
           (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
           (Pulse.Lib.PCM.Product.composable @u2 @u3 @x4 @x5 @x6 @x7)
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.op@tok @u2 @u3) @x4) @x5) @x6)
            @x7)
           (FStar.Pervasives.Native.Mktuple2
            @u2
            @u3
            @x4
            @x5
            (FStar.PCM.__proj__Mkpcm___item__one
             @u2
             @x4
             (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x6))
            (FStar.PCM.__proj__Mkpcm___item__one
             @u3
             @x5
             (FStar.PCM.__proj__Mkpcm__item__p @u3 @x5 @x7)))))
         @x8)
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_5b26b1a5e89bba21256d00ba460fe89b @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_5b26b1a5e89bba21256d00ba460fe89b))
  :named refinement_interpretation_Tm_refine_5b26b1a5e89bba21256d00ba460fe89b))
; haseq for Tm_refine_5b26b1a5e89bba21256d00ba460fe89b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_5b26b1a5e89bba21256d00ba460fe89b @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_5b26b1a5e89bba21256d00ba460fe89b @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_5b26b1a5e89bba21256d00ba460fe89b))
  :named haseqTm_refine_5b26b1a5e89bba21256d00ba460fe89b))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_80e175577f2d2cfb1cb9de8b17c571a3))
  :named @kick_partial_app_80e175577f2d2cfb1cb9de8b17c571a3))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_c3fb3257b2c30571a5abd86d1584f63d))
  :named @kick_partial_app_c3fb3257b2c30571a5abd86d1584f63d))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_3c593785845a29b6abc439b25267bcd5))
  :named @kick_partial_app_3c593785845a29b6abc439b25267bcd5))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_8d0ec229f5fb38294977107a3c5de7a9))
  :named @kick_partial_app_8d0ec229f5fb38294977107a3c5de7a9))


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_89839cd554ef783ab9ed6b9984eff440))
  :named @kick_partial_app_89839cd554ef783ab9ed6b9984eff440))
















(declare-fun
 Tm_refine_f3aaf9906cd19f26481538158257fed7
 (Universe Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_f3aaf9906cd19f26481538158257fed7 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_f3aaf9906cd19f26481538158257fed7 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_f3aaf9906cd19f26481538158257fed7))
  :named refinement_kinding_Tm_refine_f3aaf9906cd19f26481538158257fed7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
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
      (Tm_refine_f3aaf9906cd19f26481538158257fed7 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
      ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
      (Valid
       ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok (U_max @u2 @u3))
           (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
          (FStar.PCM.Mkpcm_
           (U_max @u2 @u3)
           (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
           (Pulse.Lib.PCM.Product.composable @u2 @u3 @x4 @x5 @x6 @x7)
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.op@tok @u2 @u3) @x4) @x5) @x6)
            @x7)
           (FStar.Pervasives.Native.Mktuple2
            @u2
            @u3
            @x4
            @x5
            (FStar.PCM.__proj__Mkpcm___item__one
             @u2
             @x4
             (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x6))
            (FStar.PCM.__proj__Mkpcm___item__one
             @u3
             @x5
             (FStar.PCM.__proj__Mkpcm__item__p @u3 @x5 @x7)))))
         @x8)
        @x1))
      ;; def=FStar.PCM.fst(44,26-44,51); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
      (Valid
       ;; def=FStar.PCM.fst(44,26-44,51); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok (U_max @u2 @u3))
           (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
          (FStar.PCM.Mkpcm_
           (U_max @u2 @u3)
           (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
           (Pulse.Lib.PCM.Product.composable @u2 @u3 @x4 @x5 @x6 @x7)
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.op@tok @u2 @u3) @x4) @x5) @x6)
            @x7)
           (FStar.Pervasives.Native.Mktuple2
            @u2
            @u3
            @x4
            @x5
            (FStar.PCM.__proj__Mkpcm___item__one
             @u2
             @x4
             (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x6))
            (FStar.PCM.__proj__Mkpcm___item__one
             @u3
             @x5
             (FStar.PCM.__proj__Mkpcm__item__p @u3 @x5 @x7)))))
         @x9)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.PCM.__proj__Mkpcm___item__op@tok (U_max @u2 @u3))
            (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
           (FStar.PCM.Mkpcm_
            (U_max @u2 @u3)
            (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
            (Pulse.Lib.PCM.Product.composable @u2 @u3 @x4 @x5 @x6 @x7)
            (ApplyTT
             (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.op@tok @u2 @u3) @x4) @x5) @x6)
             @x7)
            (FStar.Pervasives.Native.Mktuple2
             @u2
             @u3
             @x4
             @x5
             (FStar.PCM.__proj__Mkpcm___item__one
              @u2
              @x4
              (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x6))
             (FStar.PCM.__proj__Mkpcm___item__one
              @u3
              @x5
              (FStar.PCM.__proj__Mkpcm__item__p @u3 @x5 @x7)))))
          @x8)
         @x1)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_f3aaf9906cd19f26481538158257fed7 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_f3aaf9906cd19f26481538158257fed7))
  :named refinement_interpretation_Tm_refine_f3aaf9906cd19f26481538158257fed7))
; haseq for Tm_refine_f3aaf9906cd19f26481538158257fed7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(44,2-44,52); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_f3aaf9906cd19f26481538158257fed7 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_f3aaf9906cd19f26481538158257fed7 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_f3aaf9906cd19f26481538158257fed7))
  :named haseqTm_refine_f3aaf9906cd19f26481538158257fed7))
















































(declare-fun
 Tm_refine_69cd123e4f1abe9d9f7df2ed5967af66
 (Universe Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_69cd123e4f1abe9d9f7df2ed5967af66 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_69cd123e4f1abe9d9f7df2ed5967af66 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_69cd123e4f1abe9d9f7df2ed5967af66))
  :named refinement_kinding_Tm_refine_69cd123e4f1abe9d9f7df2ed5967af66))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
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
      (Tm_refine_69cd123e4f1abe9d9f7df2ed5967af66 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
      ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
      (Valid
       ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok (U_max @u2 @u3))
           (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
          (FStar.PCM.Mkpcm_
           (U_max @u2 @u3)
           (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
           (Pulse.Lib.PCM.Product.composable @u2 @u3 @x4 @x5 @x6 @x7)
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.op@tok @u2 @u3) @x4) @x5) @x6)
            @x7)
           (FStar.Pervasives.Native.Mktuple2
            @u2
            @u3
            @x4
            @x5
            (FStar.PCM.__proj__Mkpcm___item__one
             @u2
             @x4
             (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x6))
            (FStar.PCM.__proj__Mkpcm___item__one
             @u3
             @x5
             (FStar.PCM.__proj__Mkpcm__item__p @u3 @x5 @x7)))))
         @x8)
        @x9))
      ;; def=FStar.PCM.fst(55,7-55,32); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
      (Valid
       ;; def=FStar.PCM.fst(55,7-55,32); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm___item__composable@tok (U_max @u2 @u3))
           (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
          (FStar.PCM.Mkpcm_
           (U_max @u2 @u3)
           (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
           (Pulse.Lib.PCM.Product.composable @u2 @u3 @x4 @x5 @x6 @x7)
           (ApplyTT
            (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.op@tok @u2 @u3) @x4) @x5) @x6)
            @x7)
           (FStar.Pervasives.Native.Mktuple2
            @u2
            @u3
            @x4
            @x5
            (FStar.PCM.__proj__Mkpcm___item__one
             @u2
             @x4
             (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x6))
            (FStar.PCM.__proj__Mkpcm___item__one
             @u3
             @x5
             (FStar.PCM.__proj__Mkpcm__item__p @u3 @x5 @x7)))))
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.PCM.__proj__Mkpcm___item__op@tok (U_max @u2 @u3))
             (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
            (FStar.PCM.Mkpcm_
             (U_max @u2 @u3)
             (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
             (Pulse.Lib.PCM.Product.composable @u2 @u3 @x4 @x5 @x6 @x7)
             (ApplyTT
              (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.op@tok @u2 @u3) @x4) @x5) @x6)
              @x7)
             (FStar.Pervasives.Native.Mktuple2
              @u2
              @u3
              @x4
              @x5
              (FStar.PCM.__proj__Mkpcm___item__one
               @u2
               @x4
               (FStar.PCM.__proj__Mkpcm__item__p @u2 @x4 @x6))
              (FStar.PCM.__proj__Mkpcm___item__one
               @u3
               @x5
               (FStar.PCM.__proj__Mkpcm__item__p @u3 @x5 @x7)))))
           @x8)
          @x9))
        @x1))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_69cd123e4f1abe9d9f7df2ed5967af66 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_69cd123e4f1abe9d9f7df2ed5967af66))
  :named refinement_interpretation_Tm_refine_69cd123e4f1abe9d9f7df2ed5967af66))
; haseq for Tm_refine_69cd123e4f1abe9d9f7df2ed5967af66
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(54,2-55,33); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_69cd123e4f1abe9d9f7df2ed5967af66 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_69cd123e4f1abe9d9f7df2ed5967af66 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_69cd123e4f1abe9d9f7df2ed5967af66))
  :named haseqTm_refine_69cd123e4f1abe9d9f7df2ed5967af66))




















































(declare-fun Tm_abs_c4714204b1d5751b244a9ddf812e58e8 (Universe Universe Term Term Term Term) Term)
; tot_fun_Tm_abs_c4714204b1d5751b244a9ddf812e58e8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(63,6-64,25); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (and
     (IsTotFun (Tm_abs_c4714204b1d5751b244a9ddf812e58e8 @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=Pulse.Lib.PCM.Product.fst(63,6-64,25); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
     (forall ((@x6 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_c4714204b1d5751b244a9ddf812e58e8 @u0 @u1 @x2 @x3 @x4 @x5) @x6))
       :pattern ((ApplyTT (Tm_abs_c4714204b1d5751b244a9ddf812e58e8 @u0 @u1 @x2 @x3 @x4 @x5) @x6))
       :qid tot_fun_Tm_abs_c4714204b1d5751b244a9ddf812e58e8.1)))
    :pattern ((Tm_abs_c4714204b1d5751b244a9ddf812e58e8 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid tot_fun_Tm_abs_c4714204b1d5751b244a9ddf812e58e8))
  :named tot_fun_Tm_abs_c4714204b1d5751b244a9ddf812e58e8))
; interpretation_Tm_abs_c4714204b1d5751b244a9ddf812e58e8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(63,6-64,25); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_c4714204b1d5751b244a9ddf812e58e8 @u3 @u4 @x5 @x6 @x7 @x8) @x0) @x1)
      @x2)
     Tm_unit)
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_c4714204b1d5751b244a9ddf812e58e8 @u3 @u4 @x5 @x6 @x7 @x8) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_c4714204b1d5751b244a9ddf812e58e8))
  :named interpretation_Tm_abs_c4714204b1d5751b244a9ddf812e58e8))







(declare-fun Tm_abs_c6a41ced987417a5532987eb4ffde264 (Universe Universe Term Term Term Term) Term)
; tot_fun_Tm_abs_c6a41ced987417a5532987eb4ffde264
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(60,6-61,23); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (and
     (IsTotFun (Tm_abs_c6a41ced987417a5532987eb4ffde264 @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=Pulse.Lib.PCM.Product.fst(60,6-61,23); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
     (forall ((@x6 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_c6a41ced987417a5532987eb4ffde264 @u0 @u1 @x2 @x3 @x4 @x5) @x6))
       :pattern ((ApplyTT (Tm_abs_c6a41ced987417a5532987eb4ffde264 @u0 @u1 @x2 @x3 @x4 @x5) @x6))
       :qid tot_fun_Tm_abs_c6a41ced987417a5532987eb4ffde264.1)))
    :pattern ((Tm_abs_c6a41ced987417a5532987eb4ffde264 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid tot_fun_Tm_abs_c6a41ced987417a5532987eb4ffde264))
  :named tot_fun_Tm_abs_c6a41ced987417a5532987eb4ffde264))
; interpretation_Tm_abs_c6a41ced987417a5532987eb4ffde264
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(60,6-61,23); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_c6a41ced987417a5532987eb4ffde264 @u3 @u4 @x5 @x6 @x7 @x8) @x0) @x1)
      @x2)
     Tm_unit)
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_c6a41ced987417a5532987eb4ffde264 @u3 @u4 @x5 @x6 @x7 @x8) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_c6a41ced987417a5532987eb4ffde264))
  :named interpretation_Tm_abs_c6a41ced987417a5532987eb4ffde264))



(declare-fun Tm_abs_463366b624caa024c2c887aebdcc4d03 (Universe Universe Term Term Term Term) Term)
; tot_fun_Tm_abs_463366b624caa024c2c887aebdcc4d03
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(57,6-58,19); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (IsTotFun (Tm_abs_463366b624caa024c2c887aebdcc4d03 @u0 @u1 @x2 @x3 @x4 @x5))
    :pattern ((Tm_abs_463366b624caa024c2c887aebdcc4d03 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid tot_fun_Tm_abs_463366b624caa024c2c887aebdcc4d03))
  :named tot_fun_Tm_abs_463366b624caa024c2c887aebdcc4d03))
; interpretation_Tm_abs_463366b624caa024c2c887aebdcc4d03
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(57,6-58,19); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_463366b624caa024c2c887aebdcc4d03 @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_463366b624caa024c2c887aebdcc4d03 @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1))
    :qid interpretation_Tm_abs_463366b624caa024c2c887aebdcc4d03))
  :named interpretation_Tm_abs_463366b624caa024c2c887aebdcc4d03))



; Encoding query formula : forall (a: Type) (b: Type) (pa: FStar.PCM.pcm a) (pb: FStar.PCM.pcm b).
;   (* - Could not prove post-condition *)
;   forall (return_val: Type).
;     return_val == a & b ==>
;     (forall (return_val: Type).
;         return_val == a & b ==>
;         (forall (return_val: FStar.PCM.symrel (a & b)).
;             return_val == Pulse.Lib.PCM.Product.composable pa pb ==>
;             (forall (any_result: FStar.PCM.pcm' (a & b)).
;                 FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                   (Pulse.Lib.PCM.Product.op pa pb)
;                   (pa.p.one,
;                   pb.p.one) ==
;                 any_result ==>
;                 (forall (return_val: FStar.PCM.pcm' (a & b)).
;                     return_val ==
;                     FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                       (Pulse.Lib.PCM.Product.op pa pb)
;                       (pa.p.one,
;                       pb.p.one) ==>
;                     FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                       (Pulse.Lib.PCM.Product.op pa pb)
;                       (pa.p.one,
;                       pb.p.one) ==
;                     return_val ==>
;                     (forall (_: a & b)
;                         (_:
;                         y:
;                         (a & b)
;                           { (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                 (Pulse.Lib.PCM.Product.op pa pb)
;                                 (pa.p.one,
;                                 pb.p.one))
;                               .composable _
;                               y }).
;                         (* - Could not prove post-condition *)
;                         forall (p: Prims.pure_post Prims.unit).
;                           (forall (pure_result: Prims.unit).
;                               (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                   (Pulse.Lib.PCM.Product.op pa pb)
;                                   (pa.p.one,
;                                   pb.p.one))
;                                 .op _
;                                 _ ==
;                               (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                   (Pulse.Lib.PCM.Product.op pa pb)
;                                   (pa.p.one,
;                                   pb.p.one))
;                                 .op _
;                                 _ ==>
;                               p pure_result) ==>
;                           (forall (b: a) (b: b) (b: a) (b: b).
;                               (_, _) == ((b, b), (b, b)) ==>
;                               pa.p.composable b b /\
;                               (forall (any_result: a).
;                                   b == any_result ==>
;                                   (forall (pure_result: Prims.unit).
;                                       pa.p.op b b == pa.p.op b b ==>
;                                       pb.p.composable b b /\
;                                       (forall (any_result: b).
;                                           b == any_result ==>
;                                           (forall (pure_result: Prims.unit).
;                                               pb.p.op b b == pb.p.op b b ==> p pure_result)))))) /\
;                     (forall (any_result:
;                         FStar.PCM.lem_commutative (FStar.PCM.Mkpcm'
;                               (Pulse.Lib.PCM.Product.composable pa pb)
;                               (Pulse.Lib.PCM.Product.op pa pb)
;                               (pa.p.one,
;                               pb.p.one))).
;                         (fun _ _ ->
;                             (let (_, y1), (_, y2) = _, _ in
;                               pb.comm y1 y2)
;                             <:
;                             Prims.unit) ==
;                         any_result ==>
;                         (forall (_: a & b) (_: a & b).
;                             (* - Subtyping check failed\n  - Expected type Type got type Type *)
;                             forall (z: a & b).
;                               (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                   (Pulse.Lib.PCM.Product.op pa pb)
;                                   (pa.p.one,
;                                   pb.p.one))
;                                 .composable _
;                                 z ==>
;                               (forall (return_val: Type).
;                                   return_val == a & b ==>
;                                   (forall (return_val: Type).
;                                       return_val == a & b ==>
;                                       (forall (return_val: FStar.PCM.symrel (a & b)).
;                                           return_val == Pulse.Lib.PCM.Product.composable pa pb ==>
;                                           (forall (any_result: FStar.PCM.pcm' (a & b)).
;                                               FStar.PCM.Mkpcm'
;                                                 (Pulse.Lib.PCM.Product.composable pa pb)
;                                                 (Pulse.Lib.PCM.Product.op pa pb)
;                                                 (pa.p.one,
;                                                 pb.p.one) ==
;                                               any_result ==>
;                                               (forall (return_val: FStar.PCM.pcm' (a & b)).
;                                                   return_val ==
;                                                   FStar.PCM.Mkpcm'
;                                                     (Pulse.Lib.PCM.Product.composable pa pb)
;                                                     (Pulse.Lib.PCM.Product.op pa pb)
;                                                     (pa.p.one,
;                                                     pb.p.one) ==>
;                                                   FStar.PCM.Mkpcm'
;                                                     (Pulse.Lib.PCM.Product.composable pa pb)
;                                                     (Pulse.Lib.PCM.Product.op pa pb)
;                                                     (pa.p.one,
;                                                     pb.p.one) ==
;                                                   return_val ==>
;                                                   (forall (any_result: FStar.PCM.symrel (a & b)).
;                                                       (FStar.PCM.Mkpcm'
;                                                           (Pulse.Lib.PCM.Product.composable pa pb)
;                                                           (Pulse.Lib.PCM.Product.op pa pb)
;                                                           (pa.p.one,
;                                                           pb.p.one))
;                                                         .composable _
;                                                         z))))))) /\
;                         (forall (_: a & b)
;                             (_: a & b)
;                             (_:
;                             z:
;                             (a & b)
;                               { (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                     (Pulse.Lib.PCM.Product.op pa pb)
;                                     (pa.p.one,
;                                     pb.p.one))
;                                   .composable _
;                                   z /\
;                                 (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                     (Pulse.Lib.PCM.Product.op pa pb)
;                                     (pa.p.one,
;                                     pb.p.one))
;                                   .composable _
;                                   ((FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                         (Pulse.Lib.PCM.Product.op pa pb)
;                                         (pa.p.one,
;                                         pb.p.one))
;                                       .op _
;                                       z) }).
;                             (* - Could not prove post-condition *)
;                             forall (p: Prims.pure_post Prims.unit).
;                               (forall (pure_result: Prims.unit).
;                                   (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                       (Pulse.Lib.PCM.Product.op pa pb)
;                                       (pa.p.one,
;                                       pb.p.one))
;                                     .composable _
;                                     _ /\
;                                   (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                       (Pulse.Lib.PCM.Product.op pa pb)
;                                       (pa.p.one,
;                                       pb.p.one))
;                                     .composable ((FStar.PCM.Mkpcm'
;                                           (Pulse.Lib.PCM.Product.composable pa pb)
;                                           (Pulse.Lib.PCM.Product.op pa pb)
;                                           (pa.p.one,
;                                           pb.p.one))
;                                         .op _
;                                         _)
;                                     _ /\
;                                   (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                       (Pulse.Lib.PCM.Product.op pa pb)
;                                       (pa.p.one,
;                                       pb.p.one))
;                                     .op _
;                                     ((FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                           (Pulse.Lib.PCM.Product.op pa pb)
;                                           (pa.p.one,
;                                           pb.p.one))
;                                         .op _
;                                         _) ==
;                                   (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                       (Pulse.Lib.PCM.Product.op pa pb)
;                                       (pa.p.one,
;                                       pb.p.one))
;                                     .op ((FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                           (Pulse.Lib.PCM.Product.op pa pb)
;                                           (pa.p.one,
;                                           pb.p.one))
;                                         .op _
;                                         _)
;                                     _ ==>
;                                   p pure_result) ==>
;                               (forall (b: a) (b: b) (b: a) (b: b) (b: a) (b: b).
;                                   (_, _, _) == ((b, b), (b, b), (b, b)) ==>
;                                   pa.p.composable b b /\ pa.p.composable b (pa.p.op b b) /\
;                                   (forall (any_result: a).
;                                       b == any_result ==>
;                                       (forall (pure_result: Prims.unit).
;                                           pa.p.composable b b /\ pa.p.composable (pa.p.op b b) b /\
;                                           pa.p.op b (pa.p.op b b) == pa.p.op (pa.p.op b b) b ==>
;                                           pb.p.composable b b /\ pb.p.composable b (pb.p.op b b) /\
;                                           (forall (any_result: b).
;                                               b == any_result ==>
;                                               (forall (pure_result: Prims.unit).
;                                                   pb.p.composable b b /\
;                                                   pb.p.composable (pb.p.op b b) b /\
;                                                   pb.p.op b (pb.p.op b b) == pb.p.op (pb.p.op b b) b ==>
;                                                   p pure_result)))))) /\
;                         (forall (any_result:
;                             FStar.PCM.lem_assoc_l (FStar.PCM.Mkpcm'
;                                   (Pulse.Lib.PCM.Product.composable pa pb)
;                                   (Pulse.Lib.PCM.Product.op pa pb)
;                                   (pa.p.one,
;                                   pb.p.one))).
;                             (fun _ _ _ ->
;                                 (let (_, y1), (_, y2), (_, y3) = _, _, _ in
;                                   pb.assoc y1 y2 y3)
;                                 <:
;                                 Prims.unit) ==
;                             any_result ==>
;                             (forall (_: a & b) (_: a & b).
;                                 (* - Subtyping check failed\n  - Expected type Type got type Type *)
;                                 forall (z: a & b).
;                                   (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                       (Pulse.Lib.PCM.Product.op pa pb)
;                                       (pa.p.one,
;                                       pb.p.one))
;                                     .composable _
;                                     _ ==>
;                                   (forall (return_val: Type).
;                                       return_val == a & b ==>
;                                       (forall (return_val: Type).
;                                           return_val == a & b ==>
;                                           (forall (return_val: FStar.PCM.symrel (a & b)).
;                                               return_val == Pulse.Lib.PCM.Product.composable pa pb ==>
;                                               (forall (any_result: FStar.PCM.pcm' (a & b)).
;                                                   FStar.PCM.Mkpcm'
;                                                     (Pulse.Lib.PCM.Product.composable pa pb)
;                                                     (Pulse.Lib.PCM.Product.op pa pb)
;                                                     (pa.p.one,
;                                                     pb.p.one) ==
;                                                   any_result ==>
;                                                   (forall (return_val: FStar.PCM.pcm' (a & b)).
;                                                       return_val ==
;                                                       FStar.PCM.Mkpcm'
;                                                         (Pulse.Lib.PCM.Product.composable pa pb)
;                                                         (Pulse.Lib.PCM.Product.op pa pb)
;                                                         (pa.p.one,
;                                                         pb.p.one) ==>
;                                                       FStar.PCM.Mkpcm'
;                                                         (Pulse.Lib.PCM.Product.composable pa pb)
;                                                         (Pulse.Lib.PCM.Product.op pa pb)
;                                                         (pa.p.one,
;                                                         pb.p.one) ==
;                                                       return_val ==>
;                                                       (forall (any_result: FStar.PCM.symrel (a & b))
;                                                         .
;                                                           (FStar.PCM.Mkpcm'
;                                                               (Pulse.Lib.PCM.Product.composable pa
;                                                                   pb)
;                                                               (Pulse.Lib.PCM.Product.op pa pb)
;                                                               (pa.p.one,
;                                                               pb.p.one))
;                                                             .composable _
;                                                             _))))))) /\
;                             (forall (_: a & b)
;                                 (_: a & b)
;                                 (_:
;                                 z:
;                                 (a & b)
;                                   { (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                         (Pulse.Lib.PCM.Product.op pa pb)
;                                         (pa.p.one,
;                                         pb.p.one))
;                                       .composable _
;                                       _ /\
;                                     (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                         (Pulse.Lib.PCM.Product.op pa pb)
;                                         (pa.p.one,
;                                         pb.p.one))
;                                       .composable ((FStar.PCM.Mkpcm'
;                                             (Pulse.Lib.PCM.Product.composable pa pb)
;                                             (Pulse.Lib.PCM.Product.op pa pb)
;                                             (pa.p.one,
;                                             pb.p.one))
;                                           .op _
;                                           _)
;                                       z }).
;                                 (* - Could not prove post-condition *)
;                                 forall (p: Prims.pure_post Prims.unit).
;                                   (forall (pure_result: Prims.unit).
;                                       (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                           (Pulse.Lib.PCM.Product.op pa pb)
;                                           (pa.p.one,
;                                           pb.p.one))
;                                         .composable _
;                                         _ /\
;                                       (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                           (Pulse.Lib.PCM.Product.op pa pb)
;                                           (pa.p.one,
;                                           pb.p.one))
;                                         .composable _
;                                         ((FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                               (Pulse.Lib.PCM.Product.op pa pb)
;                                               (pa.p.one,
;                                               pb.p.one))
;                                             .op _
;                                             _) /\
;                                       (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                           (Pulse.Lib.PCM.Product.op pa pb)
;                                           (pa.p.one,
;                                           pb.p.one))
;                                         .op _
;                                         ((FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                               (Pulse.Lib.PCM.Product.op pa pb)
;                                               (pa.p.one,
;                                               pb.p.one))
;                                             .op _
;                                             _) ==
;                                       (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                           (Pulse.Lib.PCM.Product.op pa pb)
;                                           (pa.p.one,
;                                           pb.p.one))
;                                         .op ((FStar.PCM.Mkpcm'
;                                               (Pulse.Lib.PCM.Product.composable pa pb)
;                                               (Pulse.Lib.PCM.Product.op pa pb)
;                                               (pa.p.one,
;                                               pb.p.one))
;                                             .op _
;                                             _)
;                                         _ ==>
;                                       p pure_result) ==>
;                                   (forall (b: a) (b: b) (b: a) (b: b) (b: a) (b: b).
;                                       (_, _, _) == ((b, b), (b, b), (b, b)) ==>
;                                       pa.p.composable b b /\ pa.p.composable (pa.p.op b b) b /\
;                                       (forall (any_result: a).
;                                           b == any_result ==>
;                                           (forall (pure_result: Prims.unit).
;                                               pa.p.composable b b /\ pa.p.composable b (pa.p.op b b) /\
;                                               pa.p.op b (pa.p.op b b) == pa.p.op (pa.p.op b b) b ==>
;                                               pb.p.composable b b /\ pb.p.composable (pb.p.op b b) b /\
;                                               (forall (any_result: b).
;                                                   b == any_result ==>
;                                                   (forall (pure_result: Prims.unit).
;                                                       pb.p.composable b b /\
;                                                       pb.p.composable b (pb.p.op b b) /\
;                                                       pb.p.op b (pb.p.op b b) ==
;                                                       pb.p.op (pb.p.op b b) b ==>
;                                                       p pure_result)))))) /\
;                             (forall (any_result:
;                                 FStar.PCM.lem_assoc_r (FStar.PCM.Mkpcm'
;                                       (Pulse.Lib.PCM.Product.composable pa pb)
;                                       (Pulse.Lib.PCM.Product.op pa pb)
;                                       (pa.p.one,
;                                       pb.p.one))).
;                                 (fun _ _ _ ->
;                                     (let (_, y1), (_, y2), (_, y3) = _, _, _ in
;                                       pb.assoc_r y1 y2 y3)
;                                     <:
;                                     Prims.unit) ==
;                                 any_result ==>
;                                 (forall (_: a & b).
;                                     (* - Could not prove post-condition *)
;                                     forall (p: Prims.pure_post Prims.unit).
;                                       (forall (pure_result: Prims.unit).
;                                           (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                               (Pulse.Lib.PCM.Product.op pa pb)
;                                               (pa.p.one,
;                                               pb.p.one))
;                                             .composable _
;                                             (FStar.PCM.Mkpcm'
;                                                 (Pulse.Lib.PCM.Product.composable pa pb)
;                                                 (Pulse.Lib.PCM.Product.op pa pb)
;                                                 (pa.p.one,
;                                                 pb.p.one))
;                                               .one /\
;                                           (FStar.PCM.Mkpcm' (Pulse.Lib.PCM.Product.composable pa pb)
;                                               (Pulse.Lib.PCM.Product.op pa pb)
;                                               (pa.p.one,
;                                               pb.p.one))
;                                             .op _
;                                             (FStar.PCM.Mkpcm'
;                                                 (Pulse.Lib.PCM.Product.composable pa pb)
;                                                 (Pulse.Lib.PCM.Product.op pa pb)
;                                                 (pa.p.one,
;                                                 pb.p.one))
;                                               .one ==
;                                           _ ==>
;                                           p pure_result) ==>
;                                       (forall (b: a) (b: b).
;                                           _ == (b, b) ==>
;                                           (forall (pure_result: Prims.unit).
;                                               pa.p.composable b pa.p.one /\ pa.p.op b pa.p.one == b ==>
;                                               (forall (pure_result: Prims.unit).
;                                                   pb.p.composable b pb.p.one /\
;                                                   pb.p.op b pb.p.one == b ==>
;                                                   p pure_result)))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pcm_prod’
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
       (HasType @x0 (Tm_type uu___2617))
       (HasType @x1 (Tm_type uu___2618))
       (HasType @x2 (FStar.PCM.pcm uu___2617 @x0))
       (HasType @x3 (FStar.PCM.pcm uu___2618 @x1)))
      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Tm_type (U_max uu___2617 uu___2618)))
          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
          (= @x4 (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)))
         ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 (Tm_type (U_max uu___2617 uu___2618)))
             ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
             (= @x5 (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)))
            ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType
                 @x6
                 (FStar.PCM.symrel
                  (U_max uu___2617 uu___2618)
                  (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)))
                ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                (= @x6 (Pulse.Lib.PCM.Product.composable uu___2617 uu___2618 @x0 @x1 @x2 @x3)))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType
                    @x7
                    (FStar.PCM.pcm_
                     (U_max uu___2617 uu___2618)
                     (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)))
                   ;; def=FStar.PCM.fst(70,4-70,10); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                   (=
                    (FStar.PCM.Mkpcm_
                     (U_max uu___2617 uu___2618)
                     (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)
                     (Pulse.Lib.PCM.Product.composable uu___2617 uu___2618 @x0 @x1 @x2 @x3)
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618) @x0) @x1)
                       @x2)
                      @x3)
                     (FStar.Pervasives.Native.Mktuple2
                      uu___2617
                      uu___2618
                      @x0
                      @x1
                      (FStar.PCM.__proj__Mkpcm___item__one
                       uu___2617
                       @x0
                       (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                      (FStar.PCM.__proj__Mkpcm___item__one
                       uu___2618
                       @x1
                       (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3))))
                    @x7))
                  ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType
                       @x8
                       (FStar.PCM.pcm_
                        (U_max uu___2617 uu___2618)
                        (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)))
                      ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                      (=
                       @x8
                       (FStar.PCM.Mkpcm_
                        (U_max uu___2617 uu___2618)
                        (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)
                        (Pulse.Lib.PCM.Product.composable uu___2617 uu___2618 @x0 @x1 @x2 @x3)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618) @x0)
                           @x1)
                          @x2)
                         @x3)
                        (FStar.Pervasives.Native.Mktuple2
                         uu___2617
                         uu___2618
                         @x0
                         @x1
                         (FStar.PCM.__proj__Mkpcm___item__one
                          uu___2617
                          @x0
                          (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                         (FStar.PCM.__proj__Mkpcm___item__one
                          uu___2618
                          @x1
                          (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                      ;; def=FStar.PCM.fst(70,2-70,3); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                      (=
                       (FStar.PCM.Mkpcm_
                        (U_max uu___2617 uu___2618)
                        (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)
                        (Pulse.Lib.PCM.Product.composable uu___2617 uu___2618 @x0 @x1 @x2 @x3)
                        (ApplyTT
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618) @x0)
                           @x1)
                          @x2)
                         @x3)
                        (FStar.Pervasives.Native.Mktuple2
                         uu___2617
                         uu___2618
                         @x0
                         @x1
                         (FStar.PCM.__proj__Mkpcm___item__one
                          uu___2617
                          @x0
                          (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                         (FStar.PCM.__proj__Mkpcm___item__one
                          uu___2618
                          @x1
                          (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3))))
                       @x8))
                     ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                     (and
                      ;; def=Pulse.Lib.PCM.Product.fst(51,4-68,56); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                      (forall ((@x9 Term) (@x10 Term))
                       (! (implies
                         (and
                          (HasType @x9 (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1))
                          (HasType
                           @x10
                           (Tm_refine_5b26b1a5e89bba21256d00ba460fe89b
                            uu___2617
                            uu___2618
                            @x0
                            @x1
                            @x2
                            @x3
                            @x9)))
                         ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType @x11 (Prims.pure_post U_zero Prims.unit))
                             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                             (forall ((@x12 Term))
                              (! (implies
                                (and
                                 (or label_1 (HasType @x12 Prims.unit))
                                 ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                 (or
                                  label_2
                                  ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                  (=
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (FStar.PCM.__proj__Mkpcm___item__op@tok
                                        (U_max uu___2617 uu___2618))
                                       (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1))
                                      (FStar.PCM.Mkpcm_
                                       (U_max uu___2617 uu___2618)
                                       (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)
                                       (Pulse.Lib.PCM.Product.composable
                                        uu___2617
                                        uu___2618
                                        @x0
                                        @x1
                                        @x2
                                        @x3)
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                           @x0)
                                          @x1)
                                         @x2)
                                        @x3)
                                       (FStar.Pervasives.Native.Mktuple2
                                        uu___2617
                                        uu___2618
                                        @x0
                                        @x1
                                        (FStar.PCM.__proj__Mkpcm___item__one
                                         uu___2617
                                         @x0
                                         (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                        (FStar.PCM.__proj__Mkpcm___item__one
                                         uu___2618
                                         @x1
                                         (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                     @x9)
                                    @x10)
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (FStar.PCM.__proj__Mkpcm___item__op@tok
                                        (U_max uu___2617 uu___2618))
                                       (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1))
                                      (FStar.PCM.Mkpcm_
                                       (U_max uu___2617 uu___2618)
                                       (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)
                                       (Pulse.Lib.PCM.Product.composable
                                        uu___2617
                                        uu___2618
                                        @x0
                                        @x1
                                        @x2
                                        @x3)
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                           @x0)
                                          @x1)
                                         @x2)
                                        @x3)
                                       (FStar.Pervasives.Native.Mktuple2
                                        uu___2617
                                        uu___2618
                                        @x0
                                        @x1
                                        (FStar.PCM.__proj__Mkpcm___item__one
                                         uu___2617
                                         @x0
                                         (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                        (FStar.PCM.__proj__Mkpcm___item__one
                                         uu___2618
                                         @x1
                                         (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                     @x10)
                                    @x9))))
                                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                (Valid
                                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                 (ApplyTT @x11 @x12)))
                               :pattern
                                (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                 (Valid
                                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                  (ApplyTT @x11 @x12)))
                               :qid @query.8)))
                            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                            (forall ((@x12 Term))
                             (! (implies
                               (HasType @x12 @x0)
                               ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                               (forall ((@x13 Term))
                                (! (implies
                                  (HasType @x13 @x1)
                                  ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                  (forall ((@x14 Term))
                                   (! (implies
                                     (HasType @x14 @x0)
                                     ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                     (forall ((@x15 Term))
                                      (! (implies
                                        (and
                                         (HasType @x15 @x1)
                                         ;; def=Pulse.Lib.PCM.Product.fst(56,11-58,20); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                         (=
                                          (FStar.Pervasives.Native.Mktuple2
                                           (U_max uu___2617 uu___2618)
                                           (U_max uu___2617 uu___2618)
                                           (FStar.Pervasives.Native.tuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1)
                                           (FStar.Pervasives.Native.tuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1)
                                           @x9
                                           @x10)
                                          (FStar.Pervasives.Native.Mktuple2
                                           (U_max uu___2617 uu___2618)
                                           (U_max uu___2617 uu___2618)
                                           (FStar.Pervasives.Native.tuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1)
                                           (FStar.Pervasives.Native.tuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1)
                                           (FStar.Pervasives.Native.Mktuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1
                                            @x12
                                            @x13)
                                           (FStar.Pervasives.Native.Mktuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1
                                            @x14
                                            @x15))))
                                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                        (and
                                         ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(57,17-57,19)
                                         (or
                                          label_3
                                          ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(57,17-57,19)
                                          (Valid
                                           ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(57,17-57,19)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                uu___2617)
                                               @x0)
                                              (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                             @x12)
                                            @x14)))
                                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                         (forall ((@x16 Term))
                                          (! (implies
                                            (and
                                             (HasType @x16 @x0)
                                             ;; def=FStar.PCM.fst(37,2-37,3); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                             (= @x14 @x16))
                                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                            (forall ((@x17 Term))
                                             (! (implies
                                               (and
                                                (HasType @x17 Prims.unit)
                                                ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                                (=
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                      uu___2617)
                                                     @x0)
                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                     uu___2617
                                                     @x0
                                                     @x2))
                                                   @x12)
                                                  @x14)
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                      uu___2617)
                                                     @x0)
                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                     uu___2617
                                                     @x0
                                                     @x2))
                                                   @x14)
                                                  @x12)))
                                               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                               (and
                                                ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(58,17-58,19)
                                                (or
                                                 label_4
                                                 ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(58,17-58,19)
                                                 (Valid
                                                  ;; def=FStar.PCM.fst(37,6-37,22); use=Pulse.Lib.PCM.Product.fst(58,17-58,19)
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                       uu___2618)
                                                      @x1)
                                                     (FStar.PCM.__proj__Mkpcm__item__p
                                                      uu___2618
                                                      @x1
                                                      @x3))
                                                    @x13)
                                                   @x15)))
                                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                                (forall ((@x18 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x18 @x1)
                                                    ;; def=FStar.PCM.fst(37,2-37,3); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                                    (= @x15 @x18))
                                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                                   (forall ((@x19 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x19 Prims.unit)
                                                       ;; def=FStar.PCM.fst(38,10-38,32); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                                       (=
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                             uu___2618)
                                                            @x1)
                                                           (FStar.PCM.__proj__Mkpcm__item__p
                                                            uu___2618
                                                            @x1
                                                            @x3))
                                                          @x13)
                                                         @x15)
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                             uu___2618)
                                                            @x1)
                                                           (FStar.PCM.__proj__Mkpcm__item__p
                                                            uu___2618
                                                            @x1
                                                            @x3))
                                                          @x15)
                                                         @x13)))
                                                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                                      (Valid
                                                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
                                                       (ApplyTT @x11 @x19)))
                                                     :qid @query.16)))
                                                  :qid @query.15))))
                                              :qid @query.14)))
                                           :qid @query.13))))
                                       :qid @query.12)))
                                    :qid @query.11)))
                                 :qid @query.10)))
                              :qid @query.9)))
                           :qid @query.7)))
                        :qid @query.6))
                      ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                      (forall ((@x9 Term))
                       (! (implies
                         (and
                          (HasType
                           @x9
                           (FStar.PCM.lem_commutative
                            (U_max uu___2617 uu___2618)
                            (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)
                            (FStar.PCM.Mkpcm_
                             (U_max uu___2617 uu___2618)
                             (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)
                             (Pulse.Lib.PCM.Product.composable uu___2617 uu___2618 @x0 @x1 @x2 @x3)
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618) @x0)
                                @x1)
                               @x2)
                              @x3)
                             (FStar.Pervasives.Native.Mktuple2
                              uu___2617
                              uu___2618
                              @x0
                              @x1
                              (FStar.PCM.__proj__Mkpcm___item__one
                               uu___2617
                               @x0
                               (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                              (FStar.PCM.__proj__Mkpcm___item__one
                               uu___2618
                               @x1
                               (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3))))))
                          ;; def=FStar.PCM.fst(71,2-71,6); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                          (=
                           (Tm_abs_463366b624caa024c2c887aebdcc4d03
                            uu___2617
                            uu___2618
                            @x0
                            @x1
                            @x2
                            @x3)
                           @x9))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                         (and
                          ;; def=Pulse.Lib.PCM.Product.fst(51,4-68,56); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                          (forall ((@x10 Term) (@x11 Term))
                           (! (implies
                             (and
                              (HasType
                               @x10
                               (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1))
                              (HasType
                               @x11
                               (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)))
                             ;; def=Pulse.Lib.PCM.Product.fst(60,6-61,23); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                             (forall ((@x12 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x12
                                  (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1))
                                 ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                 (Valid
                                  ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                       (U_max uu___2617 uu___2618))
                                      (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1))
                                     (FStar.PCM.Mkpcm_
                                      (U_max uu___2617 uu___2618)
                                      (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)
                                      (Pulse.Lib.PCM.Product.composable
                                       uu___2617
                                       uu___2618
                                       @x0
                                       @x1
                                       @x2
                                       @x3)
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                          @x0)
                                         @x1)
                                        @x2)
                                       @x3)
                                      (FStar.Pervasives.Native.Mktuple2
                                       uu___2617
                                       uu___2618
                                       @x0
                                       @x1
                                       (FStar.PCM.__proj__Mkpcm___item__one
                                        uu___2617
                                        @x0
                                        (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                       (FStar.PCM.__proj__Mkpcm___item__one
                                        uu___2618
                                        @x1
                                        (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                    @x11)
                                   @x12)))
                                ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                (forall ((@x13 Term))
                                 (! (implies
                                   (and
                                    (HasType @x13 (Tm_type (U_max uu___2617 uu___2618)))
                                    ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                    (=
                                     @x13
                                     (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)))
                                   ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                   (forall ((@x14 Term))
                                    (! (implies
                                      (and
                                       (HasType @x14 (Tm_type (U_max uu___2617 uu___2618)))
                                       ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                       (=
                                        @x14
                                        (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)))
                                      ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                      (forall ((@x15 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x15
                                           (FStar.PCM.symrel
                                            (U_max uu___2617 uu___2618)
                                            (FStar.Pervasives.Native.tuple2
                                             uu___2617
                                             uu___2618
                                             @x0
                                             @x1)))
                                          ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                          (=
                                           @x15
                                           (Pulse.Lib.PCM.Product.composable
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1
                                            @x2
                                            @x3)))
                                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                         (forall ((@x16 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x16
                                              (FStar.PCM.pcm_
                                               (U_max uu___2617 uu___2618)
                                               (FStar.Pervasives.Native.tuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1)))
                                             ;; def=FStar.PCM.fst(28,5-28,9); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                             (=
                                              (FStar.PCM.Mkpcm_
                                               (U_max uu___2617 uu___2618)
                                               (FStar.Pervasives.Native.tuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1)
                                               (Pulse.Lib.PCM.Product.composable
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1
                                                @x2
                                                @x3)
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                                   @x0)
                                                  @x1)
                                                 @x2)
                                                @x3)
                                               (FStar.Pervasives.Native.Mktuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1
                                                (FStar.PCM.__proj__Mkpcm___item__one
                                                 uu___2617
                                                 @x0
                                                 (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                                (FStar.PCM.__proj__Mkpcm___item__one
                                                 uu___2618
                                                 @x1
                                                 (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3))))
                                              @x16))
                                            ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                            (forall ((@x17 Term))
                                             (! (implies
                                               (and
                                                (HasType
                                                 @x17
                                                 (FStar.PCM.pcm_
                                                  (U_max uu___2617 uu___2618)
                                                  (FStar.Pervasives.Native.tuple2
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1)))
                                                ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                (=
                                                 @x17
                                                 (FStar.PCM.Mkpcm_
                                                  (U_max uu___2617 uu___2618)
                                                  (FStar.Pervasives.Native.tuple2
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1)
                                                  (Pulse.Lib.PCM.Product.composable
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1
                                                   @x2
                                                   @x3)
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (Pulse.Lib.PCM.Product.op@tok
                                                       uu___2617
                                                       uu___2618)
                                                      @x0)
                                                     @x1)
                                                    @x2)
                                                   @x3)
                                                  (FStar.Pervasives.Native.Mktuple2
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1
                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                    uu___2617
                                                    @x0
                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                     uu___2617
                                                     @x0
                                                     @x2))
                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                    uu___2618
                                                    @x1
                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                     uu___2618
                                                     @x1
                                                     @x3)))))
                                                ;; def=FStar.PCM.fst(28,5-28,9); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                (=
                                                 (FStar.PCM.Mkpcm_
                                                  (U_max uu___2617 uu___2618)
                                                  (FStar.Pervasives.Native.tuple2
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1)
                                                  (Pulse.Lib.PCM.Product.composable
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1
                                                   @x2
                                                   @x3)
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (Pulse.Lib.PCM.Product.op@tok
                                                       uu___2617
                                                       uu___2618)
                                                      @x0)
                                                     @x1)
                                                    @x2)
                                                   @x3)
                                                  (FStar.Pervasives.Native.Mktuple2
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1
                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                    uu___2617
                                                    @x0
                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                     uu___2617
                                                     @x0
                                                     @x2))
                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                    uu___2618
                                                    @x1
                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                     uu___2618
                                                     @x1
                                                     @x3))))
                                                 @x17))
                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                               (forall ((@x18 Term))
                                                (! (implies
                                                  (HasType
                                                   @x18
                                                   (FStar.PCM.symrel
                                                    (U_max uu___2617 uu___2618)
                                                    (FStar.Pervasives.Native.tuple2
                                                     uu___2617
                                                     uu___2618
                                                     @x0
                                                     @x1)))
                                                  ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(44,49-44,50)
                                                  (or
                                                   label_5
                                                   ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                   (Valid
                                                    ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                         (U_max uu___2617 uu___2618))
                                                        (FStar.Pervasives.Native.tuple2
                                                         uu___2617
                                                         uu___2618
                                                         @x0
                                                         @x1))
                                                       (FStar.PCM.Mkpcm_
                                                        (U_max uu___2617 uu___2618)
                                                        (FStar.Pervasives.Native.tuple2
                                                         uu___2617
                                                         uu___2618
                                                         @x0
                                                         @x1)
                                                        (Pulse.Lib.PCM.Product.composable
                                                         uu___2617
                                                         uu___2618
                                                         @x0
                                                         @x1
                                                         @x2
                                                         @x3)
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (Pulse.Lib.PCM.Product.op@tok
                                                             uu___2617
                                                             uu___2618)
                                                            @x0)
                                                           @x1)
                                                          @x2)
                                                         @x3)
                                                        (FStar.Pervasives.Native.Mktuple2
                                                         uu___2617
                                                         uu___2618
                                                         @x0
                                                         @x1
                                                         (FStar.PCM.__proj__Mkpcm___item__one
                                                          uu___2617
                                                          @x0
                                                          (FStar.PCM.__proj__Mkpcm__item__p
                                                           uu___2617
                                                           @x0
                                                           @x2))
                                                         (FStar.PCM.__proj__Mkpcm___item__one
                                                          uu___2618
                                                          @x1
                                                          (FStar.PCM.__proj__Mkpcm__item__p
                                                           uu___2618
                                                           @x1
                                                           @x3)))))
                                                      @x11)
                                                     @x12))))
                                                 :qid @query.25)))
                                              :qid @query.24)))
                                           :qid @query.23)))
                                        :qid @query.22)))
                                     :qid @query.21)))
                                  :qid @query.20)))
                               :qid @query.19)))
                            :qid @query.18))
                          ;; def=Pulse.Lib.PCM.Product.fst(51,4-68,56); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                          (forall ((@x10 Term) (@x11 Term) (@x12 Term))
                           (! (implies
                             (and
                              (HasType
                               @x10
                               (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1))
                              (HasType
                               @x11
                               (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1))
                              (HasType
                               @x12
                               (Tm_refine_f3aaf9906cd19f26481538158257fed7
                                uu___2617
                                uu___2618
                                @x0
                                @x1
                                @x2
                                @x3
                                @x11
                                @x10)))
                             ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                             (forall ((@x13 Term))
                              (! (implies
                                (and
                                 (HasType @x13 (Prims.pure_post U_zero Prims.unit))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                 (forall ((@x14 Term))
                                  (! (implies
                                    (and
                                     (or label_6 (HasType @x14 Prims.unit))
                                     ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                     (or
                                      label_7
                                      ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                      (Valid
                                       ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                            (U_max uu___2617 uu___2618))
                                           (FStar.Pervasives.Native.tuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1))
                                          (FStar.PCM.Mkpcm_
                                           (U_max uu___2617 uu___2618)
                                           (FStar.Pervasives.Native.tuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1)
                                           (Pulse.Lib.PCM.Product.composable
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1
                                            @x2
                                            @x3)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                               @x0)
                                              @x1)
                                             @x2)
                                            @x3)
                                           (FStar.Pervasives.Native.Mktuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1
                                            (FStar.PCM.__proj__Mkpcm___item__one
                                             uu___2617
                                             @x0
                                             (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                            (FStar.PCM.__proj__Mkpcm___item__one
                                             uu___2618
                                             @x1
                                             (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                         @x10)
                                        @x11)))
                                     ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                     (or
                                      label_8
                                      ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                      (Valid
                                       ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                            (U_max uu___2617 uu___2618))
                                           (FStar.Pervasives.Native.tuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1))
                                          (FStar.PCM.Mkpcm_
                                           (U_max uu___2617 uu___2618)
                                           (FStar.Pervasives.Native.tuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1)
                                           (Pulse.Lib.PCM.Product.composable
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1
                                            @x2
                                            @x3)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                               @x0)
                                              @x1)
                                             @x2)
                                            @x3)
                                           (FStar.Pervasives.Native.Mktuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1
                                            (FStar.PCM.__proj__Mkpcm___item__one
                                             uu___2617
                                             @x0
                                             (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                            (FStar.PCM.__proj__Mkpcm___item__one
                                             uu___2618
                                             @x1
                                             (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (FStar.PCM.__proj__Mkpcm___item__op@tok
                                              (U_max uu___2617 uu___2618))
                                             (FStar.Pervasives.Native.tuple2
                                              uu___2617
                                              uu___2618
                                              @x0
                                              @x1))
                                            (FStar.PCM.Mkpcm_
                                             (U_max uu___2617 uu___2618)
                                             (FStar.Pervasives.Native.tuple2
                                              uu___2617
                                              uu___2618
                                              @x0
                                              @x1)
                                             (Pulse.Lib.PCM.Product.composable
                                              uu___2617
                                              uu___2618
                                              @x0
                                              @x1
                                              @x2
                                              @x3)
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                                 @x0)
                                                @x1)
                                               @x2)
                                              @x3)
                                             (FStar.Pervasives.Native.Mktuple2
                                              uu___2617
                                              uu___2618
                                              @x0
                                              @x1
                                              (FStar.PCM.__proj__Mkpcm___item__one
                                               uu___2617
                                               @x0
                                               (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                              (FStar.PCM.__proj__Mkpcm___item__one
                                               uu___2618
                                               @x1
                                               (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                           @x10)
                                          @x11))
                                        @x12)))
                                     ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                     (or
                                      label_9
                                      ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                      (=
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (FStar.PCM.__proj__Mkpcm___item__op@tok
                                            (U_max uu___2617 uu___2618))
                                           (FStar.Pervasives.Native.tuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1))
                                          (FStar.PCM.Mkpcm_
                                           (U_max uu___2617 uu___2618)
                                           (FStar.Pervasives.Native.tuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1)
                                           (Pulse.Lib.PCM.Product.composable
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1
                                            @x2
                                            @x3)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                               @x0)
                                              @x1)
                                             @x2)
                                            @x3)
                                           (FStar.Pervasives.Native.Mktuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1
                                            (FStar.PCM.__proj__Mkpcm___item__one
                                             uu___2617
                                             @x0
                                             (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                            (FStar.PCM.__proj__Mkpcm___item__one
                                             uu___2618
                                             @x1
                                             (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                         @x10)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (FStar.PCM.__proj__Mkpcm___item__op@tok
                                             (U_max uu___2617 uu___2618))
                                            (FStar.Pervasives.Native.tuple2
                                             uu___2617
                                             uu___2618
                                             @x0
                                             @x1))
                                           (FStar.PCM.Mkpcm_
                                            (U_max uu___2617 uu___2618)
                                            (FStar.Pervasives.Native.tuple2
                                             uu___2617
                                             uu___2618
                                             @x0
                                             @x1)
                                            (Pulse.Lib.PCM.Product.composable
                                             uu___2617
                                             uu___2618
                                             @x0
                                             @x1
                                             @x2
                                             @x3)
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                                @x0)
                                               @x1)
                                              @x2)
                                             @x3)
                                            (FStar.Pervasives.Native.Mktuple2
                                             uu___2617
                                             uu___2618
                                             @x0
                                             @x1
                                             (FStar.PCM.__proj__Mkpcm___item__one
                                              uu___2617
                                              @x0
                                              (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                             (FStar.PCM.__proj__Mkpcm___item__one
                                              uu___2618
                                              @x1
                                              (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                          @x11)
                                         @x12))
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (FStar.PCM.__proj__Mkpcm___item__op@tok
                                            (U_max uu___2617 uu___2618))
                                           (FStar.Pervasives.Native.tuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1))
                                          (FStar.PCM.Mkpcm_
                                           (U_max uu___2617 uu___2618)
                                           (FStar.Pervasives.Native.tuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1)
                                           (Pulse.Lib.PCM.Product.composable
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1
                                            @x2
                                            @x3)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                               @x0)
                                              @x1)
                                             @x2)
                                            @x3)
                                           (FStar.Pervasives.Native.Mktuple2
                                            uu___2617
                                            uu___2618
                                            @x0
                                            @x1
                                            (FStar.PCM.__proj__Mkpcm___item__one
                                             uu___2617
                                             @x0
                                             (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                            (FStar.PCM.__proj__Mkpcm___item__one
                                             uu___2618
                                             @x1
                                             (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (FStar.PCM.__proj__Mkpcm___item__op@tok
                                              (U_max uu___2617 uu___2618))
                                             (FStar.Pervasives.Native.tuple2
                                              uu___2617
                                              uu___2618
                                              @x0
                                              @x1))
                                            (FStar.PCM.Mkpcm_
                                             (U_max uu___2617 uu___2618)
                                             (FStar.Pervasives.Native.tuple2
                                              uu___2617
                                              uu___2618
                                              @x0
                                              @x1)
                                             (Pulse.Lib.PCM.Product.composable
                                              uu___2617
                                              uu___2618
                                              @x0
                                              @x1
                                              @x2
                                              @x3)
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                                 @x0)
                                                @x1)
                                               @x2)
                                              @x3)
                                             (FStar.Pervasives.Native.Mktuple2
                                              uu___2617
                                              uu___2618
                                              @x0
                                              @x1
                                              (FStar.PCM.__proj__Mkpcm___item__one
                                               uu___2617
                                               @x0
                                               (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                              (FStar.PCM.__proj__Mkpcm___item__one
                                               uu___2618
                                               @x1
                                               (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                           @x10)
                                          @x11))
                                        @x12))))
                                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                    (Valid
                                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                     (ApplyTT @x13 @x14)))
                                   :pattern
                                    (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                     (Valid
                                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                      (ApplyTT @x13 @x14)))
                                   :qid @query.28)))
                                ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                (forall ((@x14 Term))
                                 (! (implies
                                   (HasType @x14 @x0)
                                   ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                   (forall ((@x15 Term))
                                    (! (implies
                                      (HasType @x15 @x1)
                                      ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                      (forall ((@x16 Term))
                                       (! (implies
                                         (HasType @x16 @x0)
                                         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                         (forall ((@x17 Term))
                                          (! (implies
                                            (HasType @x17 @x1)
                                            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                            (forall ((@x18 Term))
                                             (! (implies
                                               (HasType @x18 @x0)
                                               ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                               (forall ((@x19 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x19 @x1)
                                                   ;; def=Pulse.Lib.PCM.Product.fst(59,12-61,24); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                   (=
                                                    (FStar.Pervasives.Native.Mktuple3
                                                     (U_max uu___2617 uu___2618)
                                                     (U_max uu___2617 uu___2618)
                                                     (U_max uu___2617 uu___2618)
                                                     (FStar.Pervasives.Native.tuple2
                                                      uu___2617
                                                      uu___2618
                                                      @x0
                                                      @x1)
                                                     (FStar.Pervasives.Native.tuple2
                                                      uu___2617
                                                      uu___2618
                                                      @x0
                                                      @x1)
                                                     (FStar.Pervasives.Native.tuple2
                                                      uu___2617
                                                      uu___2618
                                                      @x0
                                                      @x1)
                                                     @x10
                                                     @x11
                                                     @x12)
                                                    (FStar.Pervasives.Native.Mktuple3
                                                     (U_max uu___2617 uu___2618)
                                                     (U_max uu___2617 uu___2618)
                                                     (U_max uu___2617 uu___2618)
                                                     (FStar.Pervasives.Native.tuple2
                                                      uu___2617
                                                      uu___2618
                                                      @x0
                                                      @x1)
                                                     (FStar.Pervasives.Native.tuple2
                                                      uu___2617
                                                      uu___2618
                                                      @x0
                                                      @x1)
                                                     (FStar.Pervasives.Native.tuple2
                                                      uu___2617
                                                      uu___2618
                                                      @x0
                                                      @x1)
                                                     (FStar.Pervasives.Native.Mktuple2
                                                      uu___2617
                                                      uu___2618
                                                      @x0
                                                      @x1
                                                      @x14
                                                      @x15)
                                                     (FStar.Pervasives.Native.Mktuple2
                                                      uu___2617
                                                      uu___2618
                                                      @x0
                                                      @x1
                                                      @x16
                                                      @x17)
                                                     (FStar.Pervasives.Native.Mktuple2
                                                      uu___2617
                                                      uu___2618
                                                      @x0
                                                      @x1
                                                      @x18
                                                      @x19))))
                                                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                  (and
                                                   ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.Product.fst(60,21-60,23)
                                                   (or
                                                    label_10
                                                    ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.Product.fst(60,21-60,23)
                                                    (Valid
                                                     ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.Product.fst(60,21-60,23)
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                          uu___2617)
                                                         @x0)
                                                        (FStar.PCM.__proj__Mkpcm__item__p
                                                         uu___2617
                                                         @x0
                                                         @x2))
                                                       @x16)
                                                      @x18)))
                                                   ;; def=FStar.PCM.fst(44,26-44,51); use=Pulse.Lib.PCM.Product.fst(60,21-60,23)
                                                   (or
                                                    label_11
                                                    ;; def=FStar.PCM.fst(44,26-44,51); use=Pulse.Lib.PCM.Product.fst(60,21-60,23)
                                                    (Valid
                                                     ;; def=FStar.PCM.fst(44,26-44,51); use=Pulse.Lib.PCM.Product.fst(60,21-60,23)
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                          uu___2617)
                                                         @x0)
                                                        (FStar.PCM.__proj__Mkpcm__item__p
                                                         uu___2617
                                                         @x0
                                                         @x2))
                                                       @x14)
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                           uu___2617)
                                                          @x0)
                                                         (FStar.PCM.__proj__Mkpcm__item__p
                                                          uu___2617
                                                          @x0
                                                          @x2))
                                                        @x16)
                                                       @x18))))
                                                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                   (forall ((@x20 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x20 @x0)
                                                       ;; def=FStar.PCM.fst(44,2-44,3); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                       (= @x18 @x20))
                                                      ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                      (forall ((@x21 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType @x21 Prims.unit)
                                                          ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                          (Valid
                                                           ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                           (ApplyTT
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                uu___2617)
                                                               @x0)
                                                              (FStar.PCM.__proj__Mkpcm__item__p
                                                               uu___2617
                                                               @x0
                                                               @x2))
                                                             @x14)
                                                            @x16))
                                                          ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                          (Valid
                                                           ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                           (ApplyTT
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                uu___2617)
                                                               @x0)
                                                              (FStar.PCM.__proj__Mkpcm__item__p
                                                               uu___2617
                                                               @x0
                                                               @x2))
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                  uu___2617)
                                                                 @x0)
                                                                (FStar.PCM.__proj__Mkpcm__item__p
                                                                 uu___2617
                                                                 @x0
                                                                 @x2))
                                                               @x14)
                                                              @x16))
                                                            @x18))
                                                          ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                          (=
                                                           (ApplyTT
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                uu___2617)
                                                               @x0)
                                                              (FStar.PCM.__proj__Mkpcm__item__p
                                                               uu___2617
                                                               @x0
                                                               @x2))
                                                             @x14)
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                 uu___2617)
                                                                @x0)
                                                               (FStar.PCM.__proj__Mkpcm__item__p
                                                                uu___2617
                                                                @x0
                                                                @x2))
                                                              @x16)
                                                             @x18))
                                                           (ApplyTT
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                uu___2617)
                                                               @x0)
                                                              (FStar.PCM.__proj__Mkpcm__item__p
                                                               uu___2617
                                                               @x0
                                                               @x2))
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                  uu___2617)
                                                                 @x0)
                                                                (FStar.PCM.__proj__Mkpcm__item__p
                                                                 uu___2617
                                                                 @x0
                                                                 @x2))
                                                               @x14)
                                                              @x16))
                                                            @x18)))
                                                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                         (and
                                                          ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.Product.fst(61,21-61,23)
                                                          (or
                                                           label_12
                                                           ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.Product.fst(61,21-61,23)
                                                           (Valid
                                                            ;; def=FStar.PCM.fst(44,6-44,22); use=Pulse.Lib.PCM.Product.fst(61,21-61,23)
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                 uu___2618)
                                                                @x1)
                                                               (FStar.PCM.__proj__Mkpcm__item__p
                                                                uu___2618
                                                                @x1
                                                                @x3))
                                                              @x17)
                                                             @x19)))
                                                          ;; def=FStar.PCM.fst(44,26-44,51); use=Pulse.Lib.PCM.Product.fst(61,21-61,23)
                                                          (or
                                                           label_13
                                                           ;; def=FStar.PCM.fst(44,26-44,51); use=Pulse.Lib.PCM.Product.fst(61,21-61,23)
                                                           (Valid
                                                            ;; def=FStar.PCM.fst(44,26-44,51); use=Pulse.Lib.PCM.Product.fst(61,21-61,23)
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                 uu___2618)
                                                                @x1)
                                                               (FStar.PCM.__proj__Mkpcm__item__p
                                                                uu___2618
                                                                @x1
                                                                @x3))
                                                              @x15)
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                  uu___2618)
                                                                 @x1)
                                                                (FStar.PCM.__proj__Mkpcm__item__p
                                                                 uu___2618
                                                                 @x1
                                                                 @x3))
                                                               @x17)
                                                              @x19))))
                                                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                          (forall ((@x22 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x22 @x1)
                                                              ;; def=FStar.PCM.fst(44,2-44,3); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                              (= @x19 @x22))
                                                             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                             (forall ((@x23 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType @x23 Prims.unit)
                                                                 ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                                 (Valid
                                                                  ;; def=FStar.PCM.fst(45,9-45,25); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                       uu___2618)
                                                                      @x1)
                                                                     (FStar.PCM.__proj__Mkpcm__item__p
                                                                      uu___2618
                                                                      @x1
                                                                      @x3))
                                                                    @x15)
                                                                   @x17))
                                                                 ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                                 (Valid
                                                                  ;; def=FStar.PCM.fst(46,9-46,34); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                       uu___2618)
                                                                      @x1)
                                                                     (FStar.PCM.__proj__Mkpcm__item__p
                                                                      uu___2618
                                                                      @x1
                                                                      @x3))
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                         uu___2618)
                                                                        @x1)
                                                                       (FStar.PCM.__proj__Mkpcm__item__p
                                                                        uu___2618
                                                                        @x1
                                                                        @x3))
                                                                      @x15)
                                                                     @x17))
                                                                   @x19))
                                                                 ;; def=FStar.PCM.fst(47,9-47,47); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                                 (=
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                       uu___2618)
                                                                      @x1)
                                                                     (FStar.PCM.__proj__Mkpcm__item__p
                                                                      uu___2618
                                                                      @x1
                                                                      @x3))
                                                                    @x15)
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                        uu___2618)
                                                                       @x1)
                                                                      (FStar.PCM.__proj__Mkpcm__item__p
                                                                       uu___2618
                                                                       @x1
                                                                       @x3))
                                                                     @x17)
                                                                    @x19))
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                       uu___2618)
                                                                      @x1)
                                                                     (FStar.PCM.__proj__Mkpcm__item__p
                                                                      uu___2618
                                                                      @x1
                                                                      @x3))
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                         uu___2618)
                                                                        @x1)
                                                                       (FStar.PCM.__proj__Mkpcm__item__p
                                                                        uu___2618
                                                                        @x1
                                                                        @x3))
                                                                      @x15)
                                                                     @x17))
                                                                   @x19)))
                                                                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                                (Valid
                                                                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
                                                                 (ApplyTT @x13 @x23)))
                                                               :qid @query.38)))
                                                            :qid @query.37))))
                                                        :qid @query.36)))
                                                     :qid @query.35))))
                                                 :qid @query.34)))
                                              :qid @query.33)))
                                           :qid @query.32)))
                                        :qid @query.31)))
                                     :qid @query.30)))
                                  :qid @query.29)))
                               :qid @query.27)))
                            :qid @query.26))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                          (forall ((@x10 Term))
                           (! (implies
                             (and
                              (HasType
                               @x10
                               (FStar.PCM.lem_assoc_l
                                (U_max uu___2617 uu___2618)
                                (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)
                                (FStar.PCM.Mkpcm_
                                 (U_max uu___2617 uu___2618)
                                 (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)
                                 (Pulse.Lib.PCM.Product.composable
                                  uu___2617
                                  uu___2618
                                  @x0
                                  @x1
                                  @x2
                                  @x3)
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618) @x0)
                                    @x1)
                                   @x2)
                                  @x3)
                                 (FStar.Pervasives.Native.Mktuple2
                                  uu___2617
                                  uu___2618
                                  @x0
                                  @x1
                                  (FStar.PCM.__proj__Mkpcm___item__one
                                   uu___2617
                                   @x0
                                   (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                  (FStar.PCM.__proj__Mkpcm___item__one
                                   uu___2618
                                   @x1
                                   (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3))))))
                              ;; def=FStar.PCM.fst(72,2-72,7); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                              (=
                               (Tm_abs_c6a41ced987417a5532987eb4ffde264
                                uu___2617
                                uu___2618
                                @x0
                                @x1
                                @x2
                                @x3)
                               @x10))
                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                             (and
                              ;; def=Pulse.Lib.PCM.Product.fst(51,4-68,56); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                              (forall ((@x11 Term) (@x12 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x11
                                   (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1))
                                  (HasType
                                   @x12
                                   (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)))
                                 ;; def=Pulse.Lib.PCM.Product.fst(63,6-64,25); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                 (forall ((@x13 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x13
                                      (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1))
                                     ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                     (Valid
                                      ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                           (U_max uu___2617 uu___2618))
                                          (FStar.Pervasives.Native.tuple2
                                           uu___2617
                                           uu___2618
                                           @x0
                                           @x1))
                                         (FStar.PCM.Mkpcm_
                                          (U_max uu___2617 uu___2618)
                                          (FStar.Pervasives.Native.tuple2
                                           uu___2617
                                           uu___2618
                                           @x0
                                           @x1)
                                          (Pulse.Lib.PCM.Product.composable
                                           uu___2617
                                           uu___2618
                                           @x0
                                           @x1
                                           @x2
                                           @x3)
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                              @x0)
                                             @x1)
                                            @x2)
                                           @x3)
                                          (FStar.Pervasives.Native.Mktuple2
                                           uu___2617
                                           uu___2618
                                           @x0
                                           @x1
                                           (FStar.PCM.__proj__Mkpcm___item__one
                                            uu___2617
                                            @x0
                                            (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                           (FStar.PCM.__proj__Mkpcm___item__one
                                            uu___2618
                                            @x1
                                            (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                        @x11)
                                       @x12)))
                                    ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                    (forall ((@x14 Term))
                                     (! (implies
                                       (and
                                        (HasType @x14 (Tm_type (U_max uu___2617 uu___2618)))
                                        ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                        (=
                                         @x14
                                         (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)))
                                       ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                       (forall ((@x15 Term))
                                        (! (implies
                                          (and
                                           (HasType @x15 (Tm_type (U_max uu___2617 uu___2618)))
                                           ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                           (=
                                            @x15
                                            (FStar.Pervasives.Native.tuple2
                                             uu___2617
                                             uu___2618
                                             @x0
                                             @x1)))
                                          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                          (forall ((@x16 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x16
                                               (FStar.PCM.symrel
                                                (U_max uu___2617 uu___2618)
                                                (FStar.Pervasives.Native.tuple2
                                                 uu___2617
                                                 uu___2618
                                                 @x0
                                                 @x1)))
                                              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                              (=
                                               @x16
                                               (Pulse.Lib.PCM.Product.composable
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1
                                                @x2
                                                @x3)))
                                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                             (forall ((@x17 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x17
                                                  (FStar.PCM.pcm_
                                                   (U_max uu___2617 uu___2618)
                                                   (FStar.Pervasives.Native.tuple2
                                                    uu___2617
                                                    uu___2618
                                                    @x0
                                                    @x1)))
                                                 ;; def=FStar.PCM.fst(28,5-28,9); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                 (=
                                                  (FStar.PCM.Mkpcm_
                                                   (U_max uu___2617 uu___2618)
                                                   (FStar.Pervasives.Native.tuple2
                                                    uu___2617
                                                    uu___2618
                                                    @x0
                                                    @x1)
                                                   (Pulse.Lib.PCM.Product.composable
                                                    uu___2617
                                                    uu___2618
                                                    @x0
                                                    @x1
                                                    @x2
                                                    @x3)
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (Pulse.Lib.PCM.Product.op@tok
                                                        uu___2617
                                                        uu___2618)
                                                       @x0)
                                                      @x1)
                                                     @x2)
                                                    @x3)
                                                   (FStar.Pervasives.Native.Mktuple2
                                                    uu___2617
                                                    uu___2618
                                                    @x0
                                                    @x1
                                                    (FStar.PCM.__proj__Mkpcm___item__one
                                                     uu___2617
                                                     @x0
                                                     (FStar.PCM.__proj__Mkpcm__item__p
                                                      uu___2617
                                                      @x0
                                                      @x2))
                                                    (FStar.PCM.__proj__Mkpcm___item__one
                                                     uu___2618
                                                     @x1
                                                     (FStar.PCM.__proj__Mkpcm__item__p
                                                      uu___2618
                                                      @x1
                                                      @x3))))
                                                  @x17))
                                                ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                (forall ((@x18 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType
                                                     @x18
                                                     (FStar.PCM.pcm_
                                                      (U_max uu___2617 uu___2618)
                                                      (FStar.Pervasives.Native.tuple2
                                                       uu___2617
                                                       uu___2618
                                                       @x0
                                                       @x1)))
                                                    ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                    (=
                                                     @x18
                                                     (FStar.PCM.Mkpcm_
                                                      (U_max uu___2617 uu___2618)
                                                      (FStar.Pervasives.Native.tuple2
                                                       uu___2617
                                                       uu___2618
                                                       @x0
                                                       @x1)
                                                      (Pulse.Lib.PCM.Product.composable
                                                       uu___2617
                                                       uu___2618
                                                       @x0
                                                       @x1
                                                       @x2
                                                       @x3)
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (Pulse.Lib.PCM.Product.op@tok
                                                           uu___2617
                                                           uu___2618)
                                                          @x0)
                                                         @x1)
                                                        @x2)
                                                       @x3)
                                                      (FStar.Pervasives.Native.Mktuple2
                                                       uu___2617
                                                       uu___2618
                                                       @x0
                                                       @x1
                                                       (FStar.PCM.__proj__Mkpcm___item__one
                                                        uu___2617
                                                        @x0
                                                        (FStar.PCM.__proj__Mkpcm__item__p
                                                         uu___2617
                                                         @x0
                                                         @x2))
                                                       (FStar.PCM.__proj__Mkpcm___item__one
                                                        uu___2618
                                                        @x1
                                                        (FStar.PCM.__proj__Mkpcm__item__p
                                                         uu___2618
                                                         @x1
                                                         @x3)))))
                                                    ;; def=FStar.PCM.fst(28,5-28,9); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                    (=
                                                     (FStar.PCM.Mkpcm_
                                                      (U_max uu___2617 uu___2618)
                                                      (FStar.Pervasives.Native.tuple2
                                                       uu___2617
                                                       uu___2618
                                                       @x0
                                                       @x1)
                                                      (Pulse.Lib.PCM.Product.composable
                                                       uu___2617
                                                       uu___2618
                                                       @x0
                                                       @x1
                                                       @x2
                                                       @x3)
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (Pulse.Lib.PCM.Product.op@tok
                                                           uu___2617
                                                           uu___2618)
                                                          @x0)
                                                         @x1)
                                                        @x2)
                                                       @x3)
                                                      (FStar.Pervasives.Native.Mktuple2
                                                       uu___2617
                                                       uu___2618
                                                       @x0
                                                       @x1
                                                       (FStar.PCM.__proj__Mkpcm___item__one
                                                        uu___2617
                                                        @x0
                                                        (FStar.PCM.__proj__Mkpcm__item__p
                                                         uu___2617
                                                         @x0
                                                         @x2))
                                                       (FStar.PCM.__proj__Mkpcm___item__one
                                                        uu___2618
                                                        @x1
                                                        (FStar.PCM.__proj__Mkpcm__item__p
                                                         uu___2618
                                                         @x1
                                                         @x3))))
                                                     @x18))
                                                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                   (forall ((@x19 Term))
                                                    (! (implies
                                                      (HasType
                                                       @x19
                                                       (FStar.PCM.symrel
                                                        (U_max uu___2617 uu___2618)
                                                        (FStar.Pervasives.Native.tuple2
                                                         uu___2617
                                                         uu___2618
                                                         @x0
                                                         @x1)))
                                                      ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.PCM.Product.fst(62,27-62,33)
                                                      (or
                                                       label_14
                                                       ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                       (Valid
                                                        ;; def=FStar.PCM.fst(30,17-30,31); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                        (ApplyTT
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                             (U_max uu___2617 uu___2618))
                                                            (FStar.Pervasives.Native.tuple2
                                                             uu___2617
                                                             uu___2618
                                                             @x0
                                                             @x1))
                                                           (FStar.PCM.Mkpcm_
                                                            (U_max uu___2617 uu___2618)
                                                            (FStar.Pervasives.Native.tuple2
                                                             uu___2617
                                                             uu___2618
                                                             @x0
                                                             @x1)
                                                            (Pulse.Lib.PCM.Product.composable
                                                             uu___2617
                                                             uu___2618
                                                             @x0
                                                             @x1
                                                             @x2
                                                             @x3)
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (Pulse.Lib.PCM.Product.op@tok
                                                                 uu___2617
                                                                 uu___2618)
                                                                @x0)
                                                               @x1)
                                                              @x2)
                                                             @x3)
                                                            (FStar.Pervasives.Native.Mktuple2
                                                             uu___2617
                                                             uu___2618
                                                             @x0
                                                             @x1
                                                             (FStar.PCM.__proj__Mkpcm___item__one
                                                              uu___2617
                                                              @x0
                                                              (FStar.PCM.__proj__Mkpcm__item__p
                                                               uu___2617
                                                               @x0
                                                               @x2))
                                                             (FStar.PCM.__proj__Mkpcm___item__one
                                                              uu___2618
                                                              @x1
                                                              (FStar.PCM.__proj__Mkpcm__item__p
                                                               uu___2618
                                                               @x1
                                                               @x3)))))
                                                          @x11)
                                                         @x12))))
                                                     :qid @query.47)))
                                                  :qid @query.46)))
                                               :qid @query.45)))
                                            :qid @query.44)))
                                         :qid @query.43)))
                                      :qid @query.42)))
                                   :qid @query.41)))
                                :qid @query.40))
                              ;; def=Pulse.Lib.PCM.Product.fst(51,4-68,56); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                              (forall ((@x11 Term) (@x12 Term) (@x13 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x11
                                   (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1))
                                  (HasType
                                   @x12
                                   (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1))
                                  (HasType
                                   @x13
                                   (Tm_refine_69cd123e4f1abe9d9f7df2ed5967af66
                                    uu___2617
                                    uu___2618
                                    @x0
                                    @x1
                                    @x2
                                    @x3
                                    @x11
                                    @x12)))
                                 ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                                 (forall ((@x14 Term))
                                  (! (implies
                                    (and
                                     (HasType @x14 (Prims.pure_post U_zero Prims.unit))
                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                     (forall ((@x15 Term))
                                      (! (implies
                                        (and
                                         (or label_15 (HasType @x15 Prims.unit))
                                         ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                         (or
                                          label_16
                                          ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                          (Valid
                                           ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                (U_max uu___2617 uu___2618))
                                               (FStar.Pervasives.Native.tuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1))
                                              (FStar.PCM.Mkpcm_
                                               (U_max uu___2617 uu___2618)
                                               (FStar.Pervasives.Native.tuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1)
                                               (Pulse.Lib.PCM.Product.composable
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1
                                                @x2
                                                @x3)
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                                   @x0)
                                                  @x1)
                                                 @x2)
                                                @x3)
                                               (FStar.Pervasives.Native.Mktuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1
                                                (FStar.PCM.__proj__Mkpcm___item__one
                                                 uu___2617
                                                 @x0
                                                 (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                                (FStar.PCM.__proj__Mkpcm___item__one
                                                 uu___2618
                                                 @x1
                                                 (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                             @x12)
                                            @x13)))
                                         ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                         (or
                                          label_17
                                          ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                          (Valid
                                           ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                (U_max uu___2617 uu___2618))
                                               (FStar.Pervasives.Native.tuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1))
                                              (FStar.PCM.Mkpcm_
                                               (U_max uu___2617 uu___2618)
                                               (FStar.Pervasives.Native.tuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1)
                                               (Pulse.Lib.PCM.Product.composable
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1
                                                @x2
                                                @x3)
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                                   @x0)
                                                  @x1)
                                                 @x2)
                                                @x3)
                                               (FStar.Pervasives.Native.Mktuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1
                                                (FStar.PCM.__proj__Mkpcm___item__one
                                                 uu___2617
                                                 @x0
                                                 (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                                (FStar.PCM.__proj__Mkpcm___item__one
                                                 uu___2618
                                                 @x1
                                                 (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                             @x11)
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                 (U_max uu___2617 uu___2618))
                                                (FStar.Pervasives.Native.tuple2
                                                 uu___2617
                                                 uu___2618
                                                 @x0
                                                 @x1))
                                               (FStar.PCM.Mkpcm_
                                                (U_max uu___2617 uu___2618)
                                                (FStar.Pervasives.Native.tuple2
                                                 uu___2617
                                                 uu___2618
                                                 @x0
                                                 @x1)
                                                (Pulse.Lib.PCM.Product.composable
                                                 uu___2617
                                                 uu___2618
                                                 @x0
                                                 @x1
                                                 @x2
                                                 @x3)
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (Pulse.Lib.PCM.Product.op@tok
                                                     uu___2617
                                                     uu___2618)
                                                    @x0)
                                                   @x1)
                                                  @x2)
                                                 @x3)
                                                (FStar.Pervasives.Native.Mktuple2
                                                 uu___2617
                                                 uu___2618
                                                 @x0
                                                 @x1
                                                 (FStar.PCM.__proj__Mkpcm___item__one
                                                  uu___2617
                                                  @x0
                                                  (FStar.PCM.__proj__Mkpcm__item__p
                                                   uu___2617
                                                   @x0
                                                   @x2))
                                                 (FStar.PCM.__proj__Mkpcm___item__one
                                                  uu___2618
                                                  @x1
                                                  (FStar.PCM.__proj__Mkpcm__item__p
                                                   uu___2618
                                                   @x1
                                                   @x3)))))
                                              @x12)
                                             @x13))))
                                         ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                         (or
                                          label_18
                                          ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                          (=
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                (U_max uu___2617 uu___2618))
                                               (FStar.Pervasives.Native.tuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1))
                                              (FStar.PCM.Mkpcm_
                                               (U_max uu___2617 uu___2618)
                                               (FStar.Pervasives.Native.tuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1)
                                               (Pulse.Lib.PCM.Product.composable
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1
                                                @x2
                                                @x3)
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                                   @x0)
                                                  @x1)
                                                 @x2)
                                                @x3)
                                               (FStar.Pervasives.Native.Mktuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1
                                                (FStar.PCM.__proj__Mkpcm___item__one
                                                 uu___2617
                                                 @x0
                                                 (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                                (FStar.PCM.__proj__Mkpcm___item__one
                                                 uu___2618
                                                 @x1
                                                 (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                             @x11)
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                 (U_max uu___2617 uu___2618))
                                                (FStar.Pervasives.Native.tuple2
                                                 uu___2617
                                                 uu___2618
                                                 @x0
                                                 @x1))
                                               (FStar.PCM.Mkpcm_
                                                (U_max uu___2617 uu___2618)
                                                (FStar.Pervasives.Native.tuple2
                                                 uu___2617
                                                 uu___2618
                                                 @x0
                                                 @x1)
                                                (Pulse.Lib.PCM.Product.composable
                                                 uu___2617
                                                 uu___2618
                                                 @x0
                                                 @x1
                                                 @x2
                                                 @x3)
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (Pulse.Lib.PCM.Product.op@tok
                                                     uu___2617
                                                     uu___2618)
                                                    @x0)
                                                   @x1)
                                                  @x2)
                                                 @x3)
                                                (FStar.Pervasives.Native.Mktuple2
                                                 uu___2617
                                                 uu___2618
                                                 @x0
                                                 @x1
                                                 (FStar.PCM.__proj__Mkpcm___item__one
                                                  uu___2617
                                                  @x0
                                                  (FStar.PCM.__proj__Mkpcm__item__p
                                                   uu___2617
                                                   @x0
                                                   @x2))
                                                 (FStar.PCM.__proj__Mkpcm___item__one
                                                  uu___2618
                                                  @x1
                                                  (FStar.PCM.__proj__Mkpcm__item__p
                                                   uu___2618
                                                   @x1
                                                   @x3)))))
                                              @x12)
                                             @x13))
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (ApplyTT
                                               (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                (U_max uu___2617 uu___2618))
                                               (FStar.Pervasives.Native.tuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1))
                                              (FStar.PCM.Mkpcm_
                                               (U_max uu___2617 uu___2618)
                                               (FStar.Pervasives.Native.tuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1)
                                               (Pulse.Lib.PCM.Product.composable
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1
                                                @x2
                                                @x3)
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                                   @x0)
                                                  @x1)
                                                 @x2)
                                                @x3)
                                               (FStar.Pervasives.Native.Mktuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1
                                                (FStar.PCM.__proj__Mkpcm___item__one
                                                 uu___2617
                                                 @x0
                                                 (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                                (FStar.PCM.__proj__Mkpcm___item__one
                                                 uu___2618
                                                 @x1
                                                 (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3)))))
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                  (U_max uu___2617 uu___2618))
                                                 (FStar.Pervasives.Native.tuple2
                                                  uu___2617
                                                  uu___2618
                                                  @x0
                                                  @x1))
                                                (FStar.PCM.Mkpcm_
                                                 (U_max uu___2617 uu___2618)
                                                 (FStar.Pervasives.Native.tuple2
                                                  uu___2617
                                                  uu___2618
                                                  @x0
                                                  @x1)
                                                 (Pulse.Lib.PCM.Product.composable
                                                  uu___2617
                                                  uu___2618
                                                  @x0
                                                  @x1
                                                  @x2
                                                  @x3)
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (Pulse.Lib.PCM.Product.op@tok
                                                      uu___2617
                                                      uu___2618)
                                                     @x0)
                                                    @x1)
                                                   @x2)
                                                  @x3)
                                                 (FStar.Pervasives.Native.Mktuple2
                                                  uu___2617
                                                  uu___2618
                                                  @x0
                                                  @x1
                                                  (FStar.PCM.__proj__Mkpcm___item__one
                                                   uu___2617
                                                   @x0
                                                   (FStar.PCM.__proj__Mkpcm__item__p
                                                    uu___2617
                                                    @x0
                                                    @x2))
                                                  (FStar.PCM.__proj__Mkpcm___item__one
                                                   uu___2618
                                                   @x1
                                                   (FStar.PCM.__proj__Mkpcm__item__p
                                                    uu___2618
                                                    @x1
                                                    @x3)))))
                                               @x11)
                                              @x12))
                                            @x13))))
                                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                        (Valid
                                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                         (ApplyTT @x14 @x15)))
                                       :pattern
                                        (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                         (Valid
                                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                          (ApplyTT @x14 @x15)))
                                       :qid @query.50)))
                                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                    (forall ((@x15 Term))
                                     (! (implies
                                       (HasType @x15 @x0)
                                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                       (forall ((@x16 Term))
                                        (! (implies
                                          (HasType @x16 @x1)
                                          ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                          (forall ((@x17 Term))
                                           (! (implies
                                             (HasType @x17 @x0)
                                             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                             (forall ((@x18 Term))
                                              (! (implies
                                                (HasType @x18 @x1)
                                                ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                (forall ((@x19 Term))
                                                 (! (implies
                                                   (HasType @x19 @x0)
                                                   ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                   (forall ((@x20 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x20 @x1)
                                                       ;; def=Pulse.Lib.PCM.Product.fst(62,14-64,26); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                       (=
                                                        (FStar.Pervasives.Native.Mktuple3
                                                         (U_max uu___2617 uu___2618)
                                                         (U_max uu___2617 uu___2618)
                                                         (U_max uu___2617 uu___2618)
                                                         (FStar.Pervasives.Native.tuple2
                                                          uu___2617
                                                          uu___2618
                                                          @x0
                                                          @x1)
                                                         (FStar.Pervasives.Native.tuple2
                                                          uu___2617
                                                          uu___2618
                                                          @x0
                                                          @x1)
                                                         (FStar.Pervasives.Native.tuple2
                                                          uu___2617
                                                          uu___2618
                                                          @x0
                                                          @x1)
                                                         @x11
                                                         @x12
                                                         @x13)
                                                        (FStar.Pervasives.Native.Mktuple3
                                                         (U_max uu___2617 uu___2618)
                                                         (U_max uu___2617 uu___2618)
                                                         (U_max uu___2617 uu___2618)
                                                         (FStar.Pervasives.Native.tuple2
                                                          uu___2617
                                                          uu___2618
                                                          @x0
                                                          @x1)
                                                         (FStar.Pervasives.Native.tuple2
                                                          uu___2617
                                                          uu___2618
                                                          @x0
                                                          @x1)
                                                         (FStar.Pervasives.Native.tuple2
                                                          uu___2617
                                                          uu___2618
                                                          @x0
                                                          @x1)
                                                         (FStar.Pervasives.Native.Mktuple2
                                                          uu___2617
                                                          uu___2618
                                                          @x0
                                                          @x1
                                                          @x15
                                                          @x16)
                                                         (FStar.Pervasives.Native.Mktuple2
                                                          uu___2617
                                                          uu___2618
                                                          @x0
                                                          @x1
                                                          @x17
                                                          @x18)
                                                         (FStar.Pervasives.Native.Mktuple2
                                                          uu___2617
                                                          uu___2618
                                                          @x0
                                                          @x1
                                                          @x19
                                                          @x20))))
                                                      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                      (and
                                                       ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.Product.fst(63,23-63,25)
                                                       (or
                                                        label_19
                                                        ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.Product.fst(63,23-63,25)
                                                        (Valid
                                                         ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.Product.fst(63,23-63,25)
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (ApplyTT
                                                             (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                              uu___2617)
                                                             @x0)
                                                            (FStar.PCM.__proj__Mkpcm__item__p
                                                             uu___2617
                                                             @x0
                                                             @x2))
                                                           @x15)
                                                          @x17)))
                                                       ;; def=FStar.PCM.fst(55,7-55,32); use=Pulse.Lib.PCM.Product.fst(63,23-63,25)
                                                       (or
                                                        label_20
                                                        ;; def=FStar.PCM.fst(55,7-55,32); use=Pulse.Lib.PCM.Product.fst(63,23-63,25)
                                                        (Valid
                                                         ;; def=FStar.PCM.fst(55,7-55,32); use=Pulse.Lib.PCM.Product.fst(63,23-63,25)
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (ApplyTT
                                                             (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                              uu___2617)
                                                             @x0)
                                                            (FStar.PCM.__proj__Mkpcm__item__p
                                                             uu___2617
                                                             @x0
                                                             @x2))
                                                           (ApplyTT
                                                            (ApplyTT
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                uu___2617)
                                                               @x0)
                                                              (FStar.PCM.__proj__Mkpcm__item__p
                                                               uu___2617
                                                               @x0
                                                               @x2))
                                                             @x15)
                                                            @x17))
                                                          @x19)))
                                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                       (forall ((@x21 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x21 @x0)
                                                           ;; def=FStar.PCM.fst(54,2-54,3); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                           (= @x19 @x21))
                                                          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                          (forall ((@x22 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x22 Prims.unit)
                                                              ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                              (Valid
                                                               ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                    uu___2617)
                                                                   @x0)
                                                                  (FStar.PCM.__proj__Mkpcm__item__p
                                                                   uu___2617
                                                                   @x0
                                                                   @x2))
                                                                 @x17)
                                                                @x19))
                                                              ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                              (Valid
                                                               ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                    uu___2617)
                                                                   @x0)
                                                                  (FStar.PCM.__proj__Mkpcm__item__p
                                                                   uu___2617
                                                                   @x0
                                                                   @x2))
                                                                 @x15)
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                     uu___2617)
                                                                    @x0)
                                                                   (FStar.PCM.__proj__Mkpcm__item__p
                                                                    uu___2617
                                                                    @x0
                                                                    @x2))
                                                                  @x17)
                                                                 @x19)))
                                                              ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                              (=
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                    uu___2617)
                                                                   @x0)
                                                                  (FStar.PCM.__proj__Mkpcm__item__p
                                                                   uu___2617
                                                                   @x0
                                                                   @x2))
                                                                 @x15)
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                     uu___2617)
                                                                    @x0)
                                                                   (FStar.PCM.__proj__Mkpcm__item__p
                                                                    uu___2617
                                                                    @x0
                                                                    @x2))
                                                                  @x17)
                                                                 @x19))
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                    uu___2617)
                                                                   @x0)
                                                                  (FStar.PCM.__proj__Mkpcm__item__p
                                                                   uu___2617
                                                                   @x0
                                                                   @x2))
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                      uu___2617)
                                                                     @x0)
                                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                                     uu___2617
                                                                     @x0
                                                                     @x2))
                                                                   @x15)
                                                                  @x17))
                                                                @x19)))
                                                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                             (and
                                                              ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.Product.fst(64,23-64,25)
                                                              (or
                                                               label_21
                                                               ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.Product.fst(64,23-64,25)
                                                               (Valid
                                                                ;; def=FStar.PCM.fst(54,7-54,23); use=Pulse.Lib.PCM.Product.fst(64,23-64,25)
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                     uu___2618)
                                                                    @x1)
                                                                   (FStar.PCM.__proj__Mkpcm__item__p
                                                                    uu___2618
                                                                    @x1
                                                                    @x3))
                                                                  @x16)
                                                                 @x18)))
                                                              ;; def=FStar.PCM.fst(55,7-55,32); use=Pulse.Lib.PCM.Product.fst(64,23-64,25)
                                                              (or
                                                               label_22
                                                               ;; def=FStar.PCM.fst(55,7-55,32); use=Pulse.Lib.PCM.Product.fst(64,23-64,25)
                                                               (Valid
                                                                ;; def=FStar.PCM.fst(55,7-55,32); use=Pulse.Lib.PCM.Product.fst(64,23-64,25)
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                     uu___2618)
                                                                    @x1)
                                                                   (FStar.PCM.__proj__Mkpcm__item__p
                                                                    uu___2618
                                                                    @x1
                                                                    @x3))
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (ApplyTT
                                                                      (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                       uu___2618)
                                                                      @x1)
                                                                     (FStar.PCM.__proj__Mkpcm__item__p
                                                                      uu___2618
                                                                      @x1
                                                                      @x3))
                                                                    @x16)
                                                                   @x18))
                                                                 @x20)))
                                                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                              (forall ((@x23 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType @x23 @x1)
                                                                  ;; def=FStar.PCM.fst(54,2-54,3); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                                  (= @x20 @x23))
                                                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                                 (forall ((@x24 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType @x24 Prims.unit)
                                                                     ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                                     (Valid
                                                                      ;; def=FStar.PCM.fst(57,7-57,23); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                           uu___2618)
                                                                          @x1)
                                                                         (FStar.PCM.__proj__Mkpcm__item__p
                                                                          uu___2618
                                                                          @x1
                                                                          @x3))
                                                                        @x18)
                                                                       @x20))
                                                                     ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                                     (Valid
                                                                      ;; def=FStar.PCM.fst(58,7-58,32); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                           uu___2618)
                                                                          @x1)
                                                                         (FStar.PCM.__proj__Mkpcm__item__p
                                                                          uu___2618
                                                                          @x1
                                                                          @x3))
                                                                        @x16)
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (ApplyTT
                                                                           (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                            uu___2618)
                                                                           @x1)
                                                                          (FStar.PCM.__proj__Mkpcm__item__p
                                                                           uu___2618
                                                                           @x1
                                                                           @x3))
                                                                         @x18)
                                                                        @x20)))
                                                                     ;; def=FStar.PCM.fst(59,7-59,45); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                                     (=
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                           uu___2618)
                                                                          @x1)
                                                                         (FStar.PCM.__proj__Mkpcm__item__p
                                                                          uu___2618
                                                                          @x1
                                                                          @x3))
                                                                        @x16)
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (ApplyTT
                                                                           (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                            uu___2618)
                                                                           @x1)
                                                                          (FStar.PCM.__proj__Mkpcm__item__p
                                                                           uu___2618
                                                                           @x1
                                                                           @x3))
                                                                         @x18)
                                                                        @x20))
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                           uu___2618)
                                                                          @x1)
                                                                         (FStar.PCM.__proj__Mkpcm__item__p
                                                                          uu___2618
                                                                          @x1
                                                                          @x3))
                                                                        (ApplyTT
                                                                         (ApplyTT
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                             uu___2618)
                                                                            @x1)
                                                                           (FStar.PCM.__proj__Mkpcm__item__p
                                                                            uu___2618
                                                                            @x1
                                                                            @x3))
                                                                          @x16)
                                                                         @x18))
                                                                       @x20)))
                                                                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                                    (Valid
                                                                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
                                                                     (ApplyTT @x14 @x24)))
                                                                   :qid @query.60)))
                                                                :qid @query.59))))
                                                            :qid @query.58)))
                                                         :qid @query.57))))
                                                     :qid @query.56)))
                                                  :qid @query.55)))
                                               :qid @query.54)))
                                            :qid @query.53)))
                                         :qid @query.52)))
                                      :qid @query.51)))
                                   :qid @query.49)))
                                :qid @query.48))
                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                              (forall ((@x11 Term))
                               (! (implies
                                 (and
                                  (HasType
                                   @x11
                                   (FStar.PCM.lem_assoc_r
                                    (U_max uu___2617 uu___2618)
                                    (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)
                                    (FStar.PCM.Mkpcm_
                                     (U_max uu___2617 uu___2618)
                                     (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1)
                                     (Pulse.Lib.PCM.Product.composable
                                      uu___2617
                                      uu___2618
                                      @x0
                                      @x1
                                      @x2
                                      @x3)
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (Pulse.Lib.PCM.Product.op@tok uu___2617 uu___2618)
                                         @x0)
                                        @x1)
                                       @x2)
                                      @x3)
                                     (FStar.Pervasives.Native.Mktuple2
                                      uu___2617
                                      uu___2618
                                      @x0
                                      @x1
                                      (FStar.PCM.__proj__Mkpcm___item__one
                                       uu___2617
                                       @x0
                                       (FStar.PCM.__proj__Mkpcm__item__p uu___2617 @x0 @x2))
                                      (FStar.PCM.__proj__Mkpcm___item__one
                                       uu___2618
                                       @x1
                                       (FStar.PCM.__proj__Mkpcm__item__p uu___2618 @x1 @x3))))))
                                  ;; def=FStar.PCM.fst(73,2-73,9); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                                  (=
                                   (Tm_abs_c4714204b1d5751b244a9ddf812e58e8
                                    uu___2617
                                    uu___2618
                                    @x0
                                    @x1
                                    @x2
                                    @x3)
                                   @x11))
                                 ;; def=Pulse.Lib.PCM.Product.fst(51,4-68,56); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (HasType
                                     @x12
                                     (FStar.Pervasives.Native.tuple2 uu___2617 uu___2618 @x0 @x1))
                                    ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
                                    (forall ((@x13 Term))
                                     (! (implies
                                       (and
                                        (HasType @x13 (Prims.pure_post U_zero Prims.unit))
                                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (and
                                            (or label_23 (HasType @x14 Prims.unit))
                                            ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                            (or
                                             label_24
                                             ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                             (Valid
                                              ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                   (U_max uu___2617 uu___2618))
                                                  (FStar.Pervasives.Native.tuple2
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1))
                                                 (FStar.PCM.Mkpcm_
                                                  (U_max uu___2617 uu___2618)
                                                  (FStar.Pervasives.Native.tuple2
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1)
                                                  (Pulse.Lib.PCM.Product.composable
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1
                                                   @x2
                                                   @x3)
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (Pulse.Lib.PCM.Product.op@tok
                                                       uu___2617
                                                       uu___2618)
                                                      @x0)
                                                     @x1)
                                                    @x2)
                                                   @x3)
                                                  (FStar.Pervasives.Native.Mktuple2
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1
                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                    uu___2617
                                                    @x0
                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                     uu___2617
                                                     @x0
                                                     @x2))
                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                    uu___2618
                                                    @x1
                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                     uu___2618
                                                     @x1
                                                     @x3)))))
                                                @x12)
                                               (FStar.PCM.__proj__Mkpcm___item__one
                                                (U_max uu___2617 uu___2618)
                                                (FStar.Pervasives.Native.tuple2
                                                 uu___2617
                                                 uu___2618
                                                 @x0
                                                 @x1)
                                                (FStar.PCM.Mkpcm_
                                                 (U_max uu___2617 uu___2618)
                                                 (FStar.Pervasives.Native.tuple2
                                                  uu___2617
                                                  uu___2618
                                                  @x0
                                                  @x1)
                                                 (Pulse.Lib.PCM.Product.composable
                                                  uu___2617
                                                  uu___2618
                                                  @x0
                                                  @x1
                                                  @x2
                                                  @x3)
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (Pulse.Lib.PCM.Product.op@tok
                                                      uu___2617
                                                      uu___2618)
                                                     @x0)
                                                    @x1)
                                                   @x2)
                                                  @x3)
                                                 (FStar.Pervasives.Native.Mktuple2
                                                  uu___2617
                                                  uu___2618
                                                  @x0
                                                  @x1
                                                  (FStar.PCM.__proj__Mkpcm___item__one
                                                   uu___2617
                                                   @x0
                                                   (FStar.PCM.__proj__Mkpcm__item__p
                                                    uu___2617
                                                    @x0
                                                    @x2))
                                                  (FStar.PCM.__proj__Mkpcm___item__one
                                                   uu___2618
                                                   @x1
                                                   (FStar.PCM.__proj__Mkpcm__item__p
                                                    uu___2618
                                                    @x1
                                                    @x3))))))))
                                            ;; def=FStar.PCM.fst(65,9-65,26); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                            (or
                                             label_25
                                             ;; def=FStar.PCM.fst(65,9-65,26); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                             (=
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                   (U_max uu___2617 uu___2618))
                                                  (FStar.Pervasives.Native.tuple2
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1))
                                                 (FStar.PCM.Mkpcm_
                                                  (U_max uu___2617 uu___2618)
                                                  (FStar.Pervasives.Native.tuple2
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1)
                                                  (Pulse.Lib.PCM.Product.composable
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1
                                                   @x2
                                                   @x3)
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (Pulse.Lib.PCM.Product.op@tok
                                                       uu___2617
                                                       uu___2618)
                                                      @x0)
                                                     @x1)
                                                    @x2)
                                                   @x3)
                                                  (FStar.Pervasives.Native.Mktuple2
                                                   uu___2617
                                                   uu___2618
                                                   @x0
                                                   @x1
                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                    uu___2617
                                                    @x0
                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                     uu___2617
                                                     @x0
                                                     @x2))
                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                    uu___2618
                                                    @x1
                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                     uu___2618
                                                     @x1
                                                     @x3)))))
                                                @x12)
                                               (FStar.PCM.__proj__Mkpcm___item__one
                                                (U_max uu___2617 uu___2618)
                                                (FStar.Pervasives.Native.tuple2
                                                 uu___2617
                                                 uu___2618
                                                 @x0
                                                 @x1)
                                                (FStar.PCM.Mkpcm_
                                                 (U_max uu___2617 uu___2618)
                                                 (FStar.Pervasives.Native.tuple2
                                                  uu___2617
                                                  uu___2618
                                                  @x0
                                                  @x1)
                                                 (Pulse.Lib.PCM.Product.composable
                                                  uu___2617
                                                  uu___2618
                                                  @x0
                                                  @x1
                                                  @x2
                                                  @x3)
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (Pulse.Lib.PCM.Product.op@tok
                                                      uu___2617
                                                      uu___2618)
                                                     @x0)
                                                    @x1)
                                                   @x2)
                                                  @x3)
                                                 (FStar.Pervasives.Native.Mktuple2
                                                  uu___2617
                                                  uu___2618
                                                  @x0
                                                  @x1
                                                  (FStar.PCM.__proj__Mkpcm___item__one
                                                   uu___2617
                                                   @x0
                                                   (FStar.PCM.__proj__Mkpcm__item__p
                                                    uu___2617
                                                    @x0
                                                    @x2))
                                                  (FStar.PCM.__proj__Mkpcm___item__one
                                                   uu___2618
                                                   @x1
                                                   (FStar.PCM.__proj__Mkpcm__item__p
                                                    uu___2618
                                                    @x1
                                                    @x3))))))
                                              @x12)))
                                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                           (Valid
                                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                            (ApplyTT @x13 @x14)))
                                          :pattern
                                           (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                            (Valid
                                             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                             (ApplyTT @x13 @x14)))
                                          :qid @query.64)))
                                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                       (forall ((@x14 Term))
                                        (! (implies
                                          (HasType @x14 @x0)
                                          ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                          (forall ((@x15 Term))
                                           (! (implies
                                             (and
                                              (HasType @x15 @x1)
                                              ;; def=Pulse.Lib.PCM.Product.fst(65,20-65,24); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                              (=
                                               @x12
                                               (FStar.Pervasives.Native.Mktuple2
                                                uu___2617
                                                uu___2618
                                                @x0
                                                @x1
                                                @x14
                                                @x15)))
                                             ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                             (forall ((@x16 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x16 Prims.unit)
                                                 ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                                 (Valid
                                                  ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                       uu___2617)
                                                      @x0)
                                                     (FStar.PCM.__proj__Mkpcm__item__p
                                                      uu___2617
                                                      @x0
                                                      @x2))
                                                    @x14)
                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                    uu___2617
                                                    @x0
                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                     uu___2617
                                                     @x0
                                                     @x2))))
                                                 ;; def=FStar.PCM.fst(65,9-65,26); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                                 (=
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                       uu___2617)
                                                      @x0)
                                                     (FStar.PCM.__proj__Mkpcm__item__p
                                                      uu___2617
                                                      @x0
                                                      @x2))
                                                    @x14)
                                                   (FStar.PCM.__proj__Mkpcm___item__one
                                                    uu___2617
                                                    @x0
                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                     uu___2617
                                                     @x0
                                                     @x2)))
                                                  @x14))
                                                ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                                (forall ((@x17 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x17 Prims.unit)
                                                    ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                                    (Valid
                                                     ;; def=FStar.PCM.fst(64,9-64,29); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                          uu___2618)
                                                         @x1)
                                                        (FStar.PCM.__proj__Mkpcm__item__p
                                                         uu___2618
                                                         @x1
                                                         @x3))
                                                       @x15)
                                                      (FStar.PCM.__proj__Mkpcm___item__one
                                                       uu___2618
                                                       @x1
                                                       (FStar.PCM.__proj__Mkpcm__item__p
                                                        uu___2618
                                                        @x1
                                                        @x3))))
                                                    ;; def=FStar.PCM.fst(65,9-65,26); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                                    (=
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                          uu___2618)
                                                         @x1)
                                                        (FStar.PCM.__proj__Mkpcm__item__p
                                                         uu___2618
                                                         @x1
                                                         @x3))
                                                       @x15)
                                                      (FStar.PCM.__proj__Mkpcm___item__one
                                                       uu___2618
                                                       @x1
                                                       (FStar.PCM.__proj__Mkpcm__item__p
                                                        uu___2618
                                                        @x1
                                                        @x3)))
                                                     @x15))
                                                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                                   (Valid
                                                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
                                                    (ApplyTT @x13 @x17)))
                                                  :qid @query.68)))
                                               :qid @query.67)))
                                            :qid @query.66)))
                                         :qid @query.65)))
                                      :qid @query.63)))
                                   :qid @query.62)))
                                :qid @query.61))))
                            :qid @query.39))))
                        :qid @query.17))))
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

; QUERY ID: (Pulse.Lib.PCM.Product.pcm_prod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Pulse.Lib.PCM.Product.pcm_prod (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_abs_507c169032d53fba889ab7729de78d4c (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_b5e39eb9fc2e27647bf4cf6274076016 (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_abs_e563e3ead28724839f9970471b9bc95e (Universe Universe Term Term) Term)
(declare-fun Tm_abs_e58afb51575d27dc0440f1a370e79fdf (Universe Universe Term Term Term Term) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
; _: a & b -> prop
(declare-fun Tm_arrow_437642ec78973ca93c4f52d62f57387c (Universe Universe Term Term) Term)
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
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_765e02f587ee03c860b6b292c5b58c9c))
  :named @kick_partial_app_765e02f587ee03c860b6b292c5b58c9c))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (Pulse.Lib.PCM.Product.op @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.op@tok @u0 @u1) @x2) @x3) @x4) @x5)
       @x6)
      @x7))
    :pattern ((Pulse.Lib.PCM.Product.op @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid @kick_partial_app_91ac572cb64ec8dfef5aefa50b77b356))
  :named @kick_partial_app_91ac572cb64ec8dfef5aefa50b77b356))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_9844b083977179ff6d302f72f17f95a1))
  :named @kick_partial_app_9844b083977179ff6d302f72f17f95a1))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_ee98c7c8e14653383fbf5dc267214642))
  :named @kick_partial_app_ee98c7c8e14653383fbf5dc267214642))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_efbc77abf4364301c69f1bcf4a70d941))
  :named @kick_partial_app_efbc77abf4364301c69f1bcf4a70d941))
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
; interpretation_Tm_arrow_437642ec78973ca93c4f52d62f57387c
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(36,59-36,66); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_437642ec78973ca93c4f52d62f57387c @u1 @u2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.PCM.Product.fst(36,59-36,66); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4))
         (HasType (ApplyTT @x0 @x5) Prims.prop))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_437642ec78973ca93c4f52d62f57387c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_437642ec78973ca93c4f52d62f57387c @u1 @u2 @x3 @x4)))
    :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_437642ec78973ca93c4f52d62f57387c))
  :named Pulse.Lib.PCM.Product_interpretation_Tm_arrow_437642ec78973ca93c4f52d62f57387c))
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
; Equation for Pulse.Lib.PCM.Product.pcm_prod
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(49,4-49,12); use=Pulse.Lib.PCM.Product.fst(49,4-49,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.PCM.Product.pcm_prod @u0 @u1 @x2 @x3 @x4 @x5)
     (FStar.PCM.Mkpcm
      (U_max @u1 @u0)
      (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)
      (FStar.PCM.Mkpcm_
       (U_max @u1 @u0)
       (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)
       (Pulse.Lib.PCM.Product.composable @u0 @u1 @x2 @x3 @x4 @x5)
       (ApplyTT (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.PCM.Product.op@tok @u0 @u1) @x2) @x3) @x4) @x5)
       (FStar.Pervasives.Native.Mktuple2
        @u0
        @u1
        @x2
        @x3
        (FStar.PCM.__proj__Mkpcm___item__one @u0 @x2 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x2 @x4))
        (FStar.PCM.__proj__Mkpcm___item__one @u1 @x3 (FStar.PCM.__proj__Mkpcm__item__p @u1 @x3 @x5))))
      (Tm_abs_507c169032d53fba889ab7729de78d4c @u0 @u1 @x2 @x3 @x4 @x5)
      (Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e @u0 @u1 @x2 @x3 @x4 @x5)
      (Tm_abs_e58afb51575d27dc0440f1a370e79fdf @u0 @u1 @x2 @x3 @x4 @x5)
      (Tm_abs_e563e3ead28724839f9970471b9bc95e @u0 @u1 @x2 @x3)
      (Tm_abs_b5e39eb9fc2e27647bf4cf6274076016 @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((Pulse.Lib.PCM.Product.pcm_prod @u0 @u1 @x2 @x3 @x4 @x5))
    :qid equation_Pulse.Lib.PCM.Product.pcm_prod))
  :named equation_Pulse.Lib.PCM.Product.pcm_prod))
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
; interpretation_Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(60,6-61,23); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e @u3 @u4 @x5 @x6 @x7 @x8) @x0) @x1)
      @x2)
     Tm_unit)
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e @u3 @u4 @x5 @x6 @x7 @x8) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e))
  :named interpretation_Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e))
; interpretation_Tm_abs_507c169032d53fba889ab7729de78d4c
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(57,6-58,19); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
  (forall
    ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_507c169032d53fba889ab7729de78d4c @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1)
     Tm_unit)
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_507c169032d53fba889ab7729de78d4c @u2 @u3 @x4 @x5 @x6 @x7) @x0) @x1))
    :qid interpretation_Tm_abs_507c169032d53fba889ab7729de78d4c))
  :named interpretation_Tm_abs_507c169032d53fba889ab7729de78d4c))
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
; interpretation_Tm_abs_b5e39eb9fc2e27647bf4cf6274076016
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(68,28-68,54); use=Pulse.Lib.PCM.Product.fst(68,28-68,54)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_b5e39eb9fc2e27647bf4cf6274076016 @u1 @u2 @x3 @x4 @x5 @x6) @x0)
     (let ((@lb7 @x0))
      (Prims.l_and
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u1) @x3) @x5)
        (FStar.Pervasives.Native.Mktuple2_@_1 @lb7))
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x4) @x6)
        (FStar.Pervasives.Native.Mktuple2_@_2 @lb7)))))
    :pattern ((ApplyTT (Tm_abs_b5e39eb9fc2e27647bf4cf6274076016 @u1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_b5e39eb9fc2e27647bf4cf6274076016))
  :named interpretation_Tm_abs_b5e39eb9fc2e27647bf4cf6274076016))
; interpretation_Tm_abs_e563e3ead28724839f9970471b9bc95e
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(66,6-67,18); use=Pulse.Lib.PCM.Product.fst(66,6-67,18)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (= (ApplyTT (Tm_abs_e563e3ead28724839f9970471b9bc95e @u1 @u2 @x3 @x4) @x0) Tm_unit)
    :pattern ((ApplyTT (Tm_abs_e563e3ead28724839f9970471b9bc95e @u1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_e563e3ead28724839f9970471b9bc95e))
  :named interpretation_Tm_abs_e563e3ead28724839f9970471b9bc95e))
; interpretation_Tm_abs_e58afb51575d27dc0440f1a370e79fdf
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(63,6-64,25); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
  (forall
    ((@x0 Term)
     (@x1 Term)
     (@x2 Term)
     (@u3 Universe)
     (@u4 Universe)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_e58afb51575d27dc0440f1a370e79fdf @u3 @u4 @x5 @x6 @x7 @x8) @x0) @x1)
      @x2)
     Tm_unit)
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_e58afb51575d27dc0440f1a370e79fdf @u3 @u4 @x5 @x6 @x7 @x8) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_e58afb51575d27dc0440f1a370e79fdf))
  :named interpretation_Tm_abs_e58afb51575d27dc0440f1a370e79fdf))
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; kinding_Tm_arrow_437642ec78973ca93c4f52d62f57387c
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(36,59-36,66); use=Pulse.Lib.PCM.Product.fst(51,4-68,56)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_437642ec78973ca93c4f52d62f57387c @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0)))
    :pattern
     ((HasType (Tm_arrow_437642ec78973ca93c4f52d62f57387c @u0 @u1 @x2 @x3) (Tm_type (U_max @u1 @u0))))
    :qid kinding_Tm_arrow_437642ec78973ca93c4f52d62f57387c))
  :named kinding_Tm_arrow_437642ec78973ca93c4f52d62f57387c))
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
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2) (FStar.PCM.Mkpcm_@refine @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@refine))
  :named proj_equation_FStar.PCM.Mkpcm_@refine))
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
; tot_fun_Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(60,6-61,23); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (and
     (IsTotFun (Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=Pulse.Lib.PCM.Product.fst(60,6-61,23); use=Pulse.Lib.PCM.Product.fst(60,6-61,23)
     (forall ((@x6 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e @u0 @u1 @x2 @x3 @x4 @x5) @x6))
       :pattern ((ApplyTT (Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e @u0 @u1 @x2 @x3 @x4 @x5) @x6))
       :qid tot_fun_Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e.1)))
    :pattern ((Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e @u0 @u1 @x2 @x3 @x4 @x5))
    :qid tot_fun_Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e))
  :named tot_fun_Tm_abs_0bdbb9f38b24bc2841a804d4522bf99e))
; tot_fun_Tm_abs_507c169032d53fba889ab7729de78d4c
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(57,6-58,19); use=Pulse.Lib.PCM.Product.fst(57,6-58,19)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (IsTotFun (Tm_abs_507c169032d53fba889ab7729de78d4c @u0 @u1 @x2 @x3 @x4 @x5))
    :pattern ((Tm_abs_507c169032d53fba889ab7729de78d4c @u0 @u1 @x2 @x3 @x4 @x5))
    :qid tot_fun_Tm_abs_507c169032d53fba889ab7729de78d4c))
  :named tot_fun_Tm_abs_507c169032d53fba889ab7729de78d4c))
; tot_fun_Tm_abs_e58afb51575d27dc0440f1a370e79fdf
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(63,6-64,25); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (and
     (IsTotFun (Tm_abs_e58afb51575d27dc0440f1a370e79fdf @u0 @u1 @x2 @x3 @x4 @x5))
     ;; def=Pulse.Lib.PCM.Product.fst(63,6-64,25); use=Pulse.Lib.PCM.Product.fst(63,6-64,25)
     (forall ((@x6 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_e58afb51575d27dc0440f1a370e79fdf @u0 @u1 @x2 @x3 @x4 @x5) @x6))
       :pattern ((ApplyTT (Tm_abs_e58afb51575d27dc0440f1a370e79fdf @u0 @u1 @x2 @x3 @x4 @x5) @x6))
       :qid tot_fun_Tm_abs_e58afb51575d27dc0440f1a370e79fdf.1)))
    :pattern ((Tm_abs_e58afb51575d27dc0440f1a370e79fdf @u0 @u1 @x2 @x3 @x4 @x5))
    :qid tot_fun_Tm_abs_e58afb51575d27dc0440f1a370e79fdf))
  :named tot_fun_Tm_abs_e58afb51575d27dc0440f1a370e79fdf))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(49,4-49,12); use=Pulse.Lib.PCM.Product.fst(49,4-49,12)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.PCM.pcm @u0 @x2))
      (HasType @x5 (FStar.PCM.pcm @u1 @x3)))
     (HasType
      (Pulse.Lib.PCM.Product.pcm_prod @u0 @u1 @x2 @x3 @x4 @x5)
      (FStar.PCM.pcm (U_max @u1 @u0) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
    :pattern ((Pulse.Lib.PCM.Product.pcm_prod @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Pulse.Lib.PCM.Product.pcm_prod))
  :named typing_Pulse.Lib.PCM.Product.pcm_prod))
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
; typing_Tm_abs_b5e39eb9fc2e27647bf4cf6274076016
;;; Fact-ids: Name Pulse.Lib.PCM.Product.pcm_prod; Namespace Pulse.Lib.PCM.Product
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(68,28-68,54); use=Pulse.Lib.PCM.Product.fst(68,28-68,54)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_b5e39eb9fc2e27647bf4cf6274076016 @u0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_437642ec78973ca93c4f52d62f57387c @u0 @u1 @x2 @x3))
    :pattern ((Tm_abs_b5e39eb9fc2e27647bf4cf6274076016 @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_b5e39eb9fc2e27647bf4cf6274076016))
  :named typing_Tm_abs_b5e39eb9fc2e27647bf4cf6274076016))
(push) ;; push{1
; universe local constant
(declare-fun uu___408 () Universe)
; universe local constant
(declare-fun uu___409 () Universe)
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
(declare-fun
 Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-119,67); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34))
  :named refinement_kinding_Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-119,67); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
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
     (HasTypeFuel @u0 @x1 (Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.PCM.fst(119,20-119,42); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
      (Valid
       ;; def=FStar.PCM.fst(119,20-119,42); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
       (FStar.PCM.composable @u2 @x4 @x5 (FStar.Pervasives.Native.fst @u2 @u3 @x4 @x6 @x7) @x1))
      ;; def=FStar.PCM.fst(119,46-119,65); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
      (=
       (FStar.PCM.op @u2 @x4 @x5 @x1 (FStar.Pervasives.Native.fst @u2 @u3 @x4 @x6 @x7))
       (FStar.Pervasives.Native.fst @u2 @u3 @x4 @x6 @x8))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34))
  :named refinement_interpretation_Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34))
; haseq for Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-119,67); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u0 (Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid
       (Prims.hasEq @u0 (Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_dd72e1536e239ba3a5cf61dfca72ba34))
  :named haseqTm_refine_dd72e1536e239ba3a5cf61dfca72ba34))
(declare-fun
 Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-119,67); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd))
  :named refinement_kinding_Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-119,67); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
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
     (HasTypeFuel @u0 @x1 (Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.PCM.fst(119,20-119,42); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
      (Valid
       ;; def=FStar.PCM.fst(119,20-119,42); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
       (FStar.PCM.composable @u2 @x4 @x5 (FStar.Pervasives.Native.snd @u3 @u2 @x6 @x4 @x7) @x1))
      ;; def=FStar.PCM.fst(119,46-119,65); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
      (=
       (FStar.PCM.op @u2 @x4 @x5 @x1 (FStar.Pervasives.Native.snd @u3 @u2 @x6 @x4 @x7))
       (FStar.Pervasives.Native.snd @u3 @u2 @x6 @x4 @x8))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd))
  :named refinement_interpretation_Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd))
; haseq for Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-119,67); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u0 (Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid
       (Prims.hasEq @u0 (Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_03b4050e2409d7c9b0689d82a66f1dfd))
  :named haseqTm_refine_03b4050e2409d7c9b0689d82a66f1dfd))

(declare-fun Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(120,4-120,16); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
  :named refinement_kinding_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(120,4-120,16); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 Prims.unit)
           ;; def=Prims.fst(419,74-419,84); use=Prims.fst(419,92-419,102)
           (Valid
            ;; def=Prims.fst(419,74-419,84); use=Prims.fst(419,92-419,102)
            @x2))
          ;; def=Prims.fst(588,86-588,93); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
          (not
           ;; def=Prims.fst(588,86-588,93); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
           (= @x3 @x1)))
         :qid refinement_interpretation_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b.1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x2)))
    :qid refinement_interpretation_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
  :named refinement_interpretation_Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
; haseq for Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(120,4-120,16); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x0))))
    :qid haseqTm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
  :named haseqTm_refine_3b1bc98ed7702245ad88d7f144de6d8b))
; frame: b{PCM.composable pb (snd p1) frame /\ PCM.op pb frame (snd p1) == snd p2}   -> Lemma (ensures any_result)
(declare-fun
 Tm_arrow_ba3ae67b36b0315c52913147a4997258
 (Universe Universe Term Term Term Term Term Term)
 Term)
; kinding_Tm_arrow_ba3ae67b36b0315c52913147a4997258
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-120,16); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_arrow_ba3ae67b36b0315c52913147a4997258 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_arrow_ba3ae67b36b0315c52913147a4997258 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type @u0)))
    :qid kinding_Tm_arrow_ba3ae67b36b0315c52913147a4997258))
  :named kinding_Tm_arrow_ba3ae67b36b0315c52913147a4997258))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-120,16); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_ba3ae67b36b0315c52913147a4997258 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_ba3ae67b36b0315c52913147a4997258 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid Pulse.Lib.PCM.Product_pre_typing_Tm_arrow_ba3ae67b36b0315c52913147a4997258))
  :named Pulse.Lib.PCM.Product_pre_typing_Tm_arrow_ba3ae67b36b0315c52913147a4997258))
; interpretation_Tm_arrow_ba3ae67b36b0315c52913147a4997258
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-120,16); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ba3ae67b36b0315c52913147a4997258 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      ;; def=FStar.PCM.fst(119,10-120,16); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd @u1 @u2 @x3 @x4 @x5 @x6 @x7))
         (HasType (ApplyTT @x0 @x9) (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x8)))
        :pattern ((ApplyTT @x0 @x9))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_ba3ae67b36b0315c52913147a4997258.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_ba3ae67b36b0315c52913147a4997258 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_ba3ae67b36b0315c52913147a4997258))
  :named Pulse.Lib.PCM.Product_interpretation_Tm_arrow_ba3ae67b36b0315c52913147a4997258))


; frame: a{PCM.composable pa (fst p1) frame /\ PCM.op pa frame (fst p1) == fst p2}   -> Lemma (ensures any_result)
(declare-fun
 Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5
 (Universe Universe Term Term Term Term Term Term)
 Term)
; kinding_Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-120,16); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type @u0)))
    :qid kinding_Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5))
  :named kinding_Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-120,16); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid Pulse.Lib.PCM.Product_pre_typing_Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5))
  :named Pulse.Lib.PCM.Product_pre_typing_Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5))
; interpretation_Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-120,16); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      ;; def=FStar.PCM.fst(119,10-120,16); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34 @u1 @u2 @x3 @x4 @x5 @x6 @x7))
         (HasType (ApplyTT @x0 @x9) (Tm_refine_3b1bc98ed7702245ad88d7f144de6d8b @x8)))
        :pattern ((ApplyTT @x0 @x9))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5))
  :named Pulse.Lib.PCM.Product_interpretation_Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5))
; Encoding query formula : forall (a: Type) (b: Type) (pa: FStar.PCM.pcm a) (pb: FStar.PCM.pcm b) (p1: a & b) (p2: a & b).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.PCM.compatible pa (FStar.Pervasives.Native.fst p1) (FStar.Pervasives.Native.fst p2) /\
;     FStar.PCM.compatible pb (FStar.Pervasives.Native.snd p1) (FStar.Pervasives.Native.snd p2) /\
;     (forall (pure_result: Prims.unit).
;         FStar.PCM.compatible (Pulse.Lib.PCM.Product.pcm_prod pa pb) p1 p2 ==> p pure_result) ==>
;     (forall (return_val: Type).
;         return_val == a & b ==>
;         (forall (return_val: FStar.PCM.pcm (a & b)).
;             return_val == Pulse.Lib.PCM.Product.pcm_prod pa pb ==>
;             (forall (any_result: Prims.prop).
;                 FStar.PCM.compatible (Pulse.Lib.PCM.Product.pcm_prod pa pb) p1 p2 == any_result ==>
;                 (forall (frame: a).
;                     FStar.PCM.composable pa (FStar.Pervasives.Native.fst p1) frame ==>
;                     FStar.PCM.composable pa frame (FStar.Pervasives.Native.fst p1)) /\
;                 (forall (f_a:
;                     frame:
;                     a
;                       { FStar.PCM.composable pa (FStar.Pervasives.Native.fst p1) frame /\
;                         FStar.PCM.op pa frame (FStar.Pervasives.Native.fst p1) ==
;                         FStar.Pervasives.Native.fst p2 }).
;                     (* - Could not prove post-condition *)
;                     forall (p: Prims.pure_post Prims.unit).
;                       (forall (pure_result: Prims.unit). any_result ==> p pure_result) ==>
;                       (forall (frame: b).
;                           FStar.PCM.composable pb (FStar.Pervasives.Native.snd p1) frame ==>
;                           FStar.PCM.composable pb frame (FStar.Pervasives.Native.snd p1)) /\
;                       (forall (f_b:
;                           frame:
;                           b
;                             { FStar.PCM.composable pb (FStar.Pervasives.Native.snd p1) frame /\
;                               FStar.PCM.op pb frame (FStar.Pervasives.Native.snd p1) ==
;                               FStar.Pervasives.Native.snd p2 }).
;                           (* - Could not prove post-condition *)
;                           forall (p: Prims.pure_post Prims.unit).
;                             (forall (pure_result: Prims.unit). any_result ==> p pure_result) ==>
;                             FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod pa pb)
;                               p1
;                               (f_a,
;                               f_b) /\
;                             FStar.PCM.op (Pulse.Lib.PCM.Product.pcm_prod pa pb) (f_a, f_b) p1 == p2 /\
;                             (forall (pure_result: Prims.unit).
;                                 FStar.PCM.compatible (Pulse.Lib.PCM.Product.pcm_prod pa pb) p1 p2 ==>
;                                 p pure_result)) /\
;                       (forall (any_result:
;                           (
;                                 frame:
;                                   b
;                                     { FStar.PCM.composable pb (FStar.Pervasives.Native.snd p1) frame /\
;                                       FStar.PCM.op pb frame (FStar.Pervasives.Native.snd p1) ==
;                                       FStar.Pervasives.Native.snd p2 }
;                               -> FStar.Pervasives.Lemma (ensures any_result))).
;                           FStar.PCM.compatible pb
;                             (FStar.Pervasives.Native.snd p1)
;                             (FStar.Pervasives.Native.snd p2) /\
;                           (forall (pure_result: Prims.unit). any_result ==> p pure_result))) /\
;                 (forall (any_result:
;                     (
;                           frame:
;                             a
;                               { FStar.PCM.composable pa (FStar.Pervasives.Native.fst p1) frame /\
;                                 FStar.PCM.op pa frame (FStar.Pervasives.Native.fst p1) ==
;                                 FStar.Pervasives.Native.fst p2 }
;                         -> FStar.Pervasives.Lemma (ensures any_result))).
;                     FStar.PCM.compatible pa
;                       (FStar.Pervasives.Native.fst p1)
;                       (FStar.Pervasives.Native.fst p2) /\
;                     (forall (pure_result: Prims.unit). any_result ==> p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let compatible_intro’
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
       (HasType @x0 (Tm_type uu___408))
       (HasType @x1 (Tm_type uu___409))
       (HasType @x2 (FStar.PCM.pcm uu___408 @x0))
       (HasType @x3 (FStar.PCM.pcm uu___409 @x1))
       (HasType @x4 (FStar.Pervasives.Native.tuple2 uu___408 uu___409 @x0 @x1))
       (HasType @x5 (FStar.Pervasives.Native.tuple2 uu___408 uu___409 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Pulse.Lib.PCM.Product.fst(72,20-72,51); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
          (Valid
           ;; def=Pulse.Lib.PCM.Product.fst(72,20-72,51); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
           (FStar.PCM.compatible
            uu___408
            @x0
            @x2
            (FStar.Pervasives.Native.fst uu___408 uu___409 @x0 @x1 @x4)
            (FStar.Pervasives.Native.fst uu___408 uu___409 @x0 @x1 @x5)))
          ;; def=Pulse.Lib.PCM.Product.fst(72,55-72,86); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
          (Valid
           ;; def=Pulse.Lib.PCM.Product.fst(72,55-72,86); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
           (FStar.PCM.compatible
            uu___409
            @x1
            @x3
            (FStar.Pervasives.Native.snd uu___408 uu___409 @x0 @x1 @x4)
            (FStar.Pervasives.Native.snd uu___408 uu___409 @x0 @x1 @x5)))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=Pulse.Lib.PCM.Product.fst(73,19-73,52); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
              (or
               label_2
               ;; def=Pulse.Lib.PCM.Product.fst(73,19-73,52); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
               (Valid
                ;; def=Pulse.Lib.PCM.Product.fst(73,19-73,52); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
                (FStar.PCM.compatible
                 (U_max uu___408 uu___409)
                 (FStar.Pervasives.Native.tuple2 uu___408 uu___409 @x0 @x1)
                 (Pulse.Lib.PCM.Product.pcm_prod uu___408 uu___409 @x0 @x1 @x2 @x3)
                 @x4
                 @x5))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 (Tm_type (U_max uu___408 uu___409)))
             ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
             (= @x7 (FStar.Pervasives.Native.tuple2 uu___408 uu___409 @x0 @x1)))
            ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType
                 @x8
                 (FStar.PCM.pcm
                  (U_max uu___408 uu___409)
                  (FStar.Pervasives.Native.tuple2 uu___408 uu___409 @x0 @x1)))
                ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
                (= @x8 (Pulse.Lib.PCM.Product.pcm_prod uu___408 uu___409 @x0 @x1 @x2 @x3)))
               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
               (forall ((@x9 Term))
                (! (implies
                  (and
                   (HasType @x9 Prims.prop)
                   ;; def=Pulse.Lib.PCM.Product.fst(76,6-76,46); use=Pulse.Lib.PCM.Product.fst(76,6-76,46)
                   (=
                    (FStar.PCM.compatible
                     (U_max uu___408 uu___409)
                     (FStar.Pervasives.Native.tuple2 uu___408 uu___409 @x0 @x1)
                     (Pulse.Lib.PCM.Product.pcm_prod uu___408 uu___409 @x0 @x1 @x2 @x3)
                     @x4
                     @x5)
                    @x9))
                  ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
                  (and
                   ;; def=Pulse.Lib.PCM.Product.fst(80,5-82,70); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                   (forall ((@x10 Term))
                    (! (implies
                      (and
                       (HasType @x10 @x0)
                       ;; def=FStar.PCM.fst(119,20-119,42); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                       (Valid
                        ;; def=FStar.PCM.fst(119,20-119,42); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                        (FStar.PCM.composable
                         uu___408
                         @x0
                         @x2
                         (FStar.Pervasives.Native.fst uu___408 uu___409 @x0 @x1 @x4)
                         @x10)))
                      ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
                      (or
                       label_3
                       ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                       (Valid
                        ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                        (FStar.PCM.composable
                         uu___408
                         @x0
                         @x2
                         @x10
                         (FStar.Pervasives.Native.fst uu___408 uu___409 @x0 @x1 @x4)))))
                     :qid @query.6))
                   ;; def=Pulse.Lib.PCM.Product.fst(74,56-82,71); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
                   (forall ((@x10 Term))
                    (! (implies
                      (HasType
                       @x10
                       (Tm_refine_dd72e1536e239ba3a5cf61dfca72ba34
                        uu___408
                        uu___409
                        @x0
                        @x2
                        @x1
                        @x4
                        @x5))
                      ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
                      (forall ((@x11 Term))
                       (! (implies
                         (and
                          (HasType @x11 (Prims.pure_post U_zero Prims.unit))
                          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                          (forall ((@x12 Term))
                           (! (implies
                             (and
                              (or label_4 (HasType @x12 Prims.unit))
                              ;; def=Prims.fst(419,74-419,84); use=Prims.fst(419,92-419,102)
                              (or
                               label_5
                               ;; def=Prims.fst(419,74-419,84); use=Prims.fst(419,92-419,102)
                               (Valid
                                ;; def=Prims.fst(419,74-419,84); use=Prims.fst(419,92-419,102)
                                @x9)))
                             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                             (Valid
                              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                              (ApplyTT @x11 @x12)))
                            :pattern
                             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                              (Valid
                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                               (ApplyTT @x11 @x12)))
                            :qid @query.9)))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                         (and
                          ;; def=Pulse.Lib.PCM.Product.fst(82,19-82,69); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                          (forall ((@x12 Term))
                           (! (implies
                             (and
                              (HasType @x12 @x1)
                              ;; def=FStar.PCM.fst(119,20-119,42); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                              (Valid
                               ;; def=FStar.PCM.fst(119,20-119,42); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                               (FStar.PCM.composable
                                uu___409
                                @x1
                                @x3
                                (FStar.Pervasives.Native.snd uu___408 uu___409 @x0 @x1 @x4)
                                @x12)))
                             ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
                             (or
                              label_6
                              ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                              (Valid
                               ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                               (FStar.PCM.composable
                                uu___409
                                @x1
                                @x3
                                @x12
                                (FStar.Pervasives.Native.snd uu___408 uu___409 @x0 @x1 @x4)))))
                            :qid @query.10))
                          ;; def=Pulse.Lib.PCM.Product.fst(80,5-82,70); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                          (forall ((@x12 Term))
                           (! (implies
                             (HasType
                              @x12
                              (Tm_refine_03b4050e2409d7c9b0689d82a66f1dfd
                               uu___409
                               uu___408
                               @x1
                               @x3
                               @x0
                               @x4
                               @x5))
                             ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                             (forall ((@x13 Term))
                              (! (implies
                                (and
                                 (HasType @x13 (Prims.pure_post U_zero Prims.unit))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                                 (forall ((@x14 Term))
                                  (! (implies
                                    (and
                                     (or label_7 (HasType @x14 Prims.unit))
                                     ;; def=Prims.fst(419,74-419,84); use=Prims.fst(419,92-419,102)
                                     (or
                                      label_8
                                      ;; def=Prims.fst(419,74-419,84); use=Prims.fst(419,92-419,102)
                                      (Valid
                                       ;; def=Prims.fst(419,74-419,84); use=Prims.fst(419,92-419,102)
                                       @x9)))
                                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                                    (Valid
                                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                                     (ApplyTT @x13 @x14)))
                                   :pattern
                                    (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                                     (Valid
                                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                                      (ApplyTT @x13 @x14)))
                                   :qid @query.13)))
                                ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                                (and
                                 ;; def=FStar.PCM.fst(132,15-132,37); use=Pulse.Lib.PCM.Product.fst(82,19-82,35)
                                 (or
                                  label_9
                                  ;; def=FStar.PCM.fst(132,15-132,37); use=Pulse.Lib.PCM.Product.fst(82,19-82,35)
                                  (Valid
                                   ;; def=FStar.PCM.fst(132,15-132,37); use=Pulse.Lib.PCM.Product.fst(82,19-82,35)
                                   (FStar.PCM.composable
                                    (U_max uu___408 uu___409)
                                    (FStar.Pervasives.Native.tuple2 uu___408 uu___409 @x0 @x1)
                                    (Pulse.Lib.PCM.Product.pcm_prod
                                     uu___408
                                     uu___409
                                     @x0
                                     @x1
                                     @x2
                                     @x3)
                                    @x4
                                    (FStar.Pervasives.Native.Mktuple2
                                     uu___408
                                     uu___409
                                     @x0
                                     @x1
                                     @x10
                                     @x12))))
                                 ;; def=FStar.PCM.fst(132,41-132,60); use=Pulse.Lib.PCM.Product.fst(82,19-82,35)
                                 (or
                                  label_10
                                  ;; def=FStar.PCM.fst(132,41-132,60); use=Pulse.Lib.PCM.Product.fst(82,19-82,35)
                                  (=
                                   (FStar.PCM.op
                                    (U_max uu___408 uu___409)
                                    (FStar.Pervasives.Native.tuple2 uu___408 uu___409 @x0 @x1)
                                    (Pulse.Lib.PCM.Product.pcm_prod
                                     uu___408
                                     uu___409
                                     @x0
                                     @x1
                                     @x2
                                     @x3)
                                    (FStar.Pervasives.Native.Mktuple2
                                     uu___408
                                     uu___409
                                     @x0
                                     @x1
                                     @x10
                                     @x12)
                                    @x4)
                                   @x5))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                                 (forall ((@x14 Term))
                                  (! (implies
                                    (and
                                     (HasType @x14 Prims.unit)
                                     ;; def=FStar.PCM.fst(133,13-133,33); use=Pulse.Lib.PCM.Product.fst(82,19-82,35)
                                     (Valid
                                      ;; def=FStar.PCM.fst(133,13-133,33); use=Pulse.Lib.PCM.Product.fst(82,19-82,35)
                                      (FStar.PCM.compatible
                                       (U_max uu___408 uu___409)
                                       (FStar.Pervasives.Native.tuple2 uu___408 uu___409 @x0 @x1)
                                       (Pulse.Lib.PCM.Product.pcm_prod
                                        uu___408
                                        uu___409
                                        @x0
                                        @x1
                                        @x2
                                        @x3)
                                       @x4
                                       @x5)))
                                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                                    (Valid
                                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(82,19-82,69)
                                     (ApplyTT @x13 @x14)))
                                   :qid @query.14))))
                               :qid @query.12)))
                            :qid @query.11))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(80,5-82,70)
                          (forall ((@x12 Term))
                           (! (implies
                             (HasType
                              @x12
                              (Tm_arrow_ba3ae67b36b0315c52913147a4997258
                               uu___409
                               uu___408
                               @x1
                               @x3
                               @x0
                               @x4
                               @x5
                               @x9))
                             ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
                             (and
                              ;; def=FStar.PCM.fst(122,22-122,42); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
                              (or
                               label_11
                               ;; def=FStar.PCM.fst(122,22-122,42); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
                               (Valid
                                ;; def=FStar.PCM.fst(122,22-122,42); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
                                (FStar.PCM.compatible
                                 uu___409
                                 @x1
                                 @x3
                                 (FStar.Pervasives.Native.snd uu___408 uu___409 @x0 @x1 @x4)
                                 (FStar.Pervasives.Native.snd uu___408 uu___409 @x0 @x1 @x5))))
                              ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
                              (forall ((@x13 Term))
                               (! (implies
                                 (and
                                  (HasType @x13 Prims.unit)
                                  ;; def=Prims.fst(419,74-419,84); use=Prims.fst(419,92-419,102)
                                  (Valid
                                   ;; def=Prims.fst(419,74-419,84); use=Prims.fst(419,92-419,102)
                                   @x9))
                                 ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
                                 (Valid
                                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(80,5-80,20)
                                  (ApplyTT @x11 @x13)))
                                :qid @query.16))))
                            :qid @query.15))))
                        :qid @query.8)))
                     :qid @query.7))
                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(74,56-82,71)
                   (forall ((@x10 Term))
                    (! (implies
                      (HasType
                       @x10
                       (Tm_arrow_a49e264c5fcb31bbfdc4a767894737d5
                        uu___408
                        uu___409
                        @x0
                        @x2
                        @x1
                        @x4
                        @x5
                        @x9))
                      ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
                      (and
                       ;; def=FStar.PCM.fst(122,22-122,42); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
                       (or
                        label_12
                        ;; def=FStar.PCM.fst(122,22-122,42); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
                        (Valid
                         ;; def=FStar.PCM.fst(122,22-122,42); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
                         (FStar.PCM.compatible
                          uu___408
                          @x0
                          @x2
                          (FStar.Pervasives.Native.fst uu___408 uu___409 @x0 @x1 @x4)
                          (FStar.Pervasives.Native.fst uu___408 uu___409 @x0 @x1 @x5))))
                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
                       (forall ((@x11 Term))
                        (! (implies
                          (and
                           (HasType @x11 Prims.unit)
                           ;; def=Prims.fst(419,74-419,84); use=Prims.fst(419,92-419,102)
                           (Valid
                            ;; def=Prims.fst(419,74-419,84); use=Prims.fst(419,92-419,102)
                            @x9))
                          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
                          (Valid
                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(77,2-77,17)
                           (ApplyTT @x6 @x11)))
                         :qid @query.18))))
                     :qid @query.17))))
                 :qid @query.5)))
              :qid @query.4)))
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

; QUERY ID: (Pulse.Lib.PCM.Product.compatible_intro, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.PCM.frame_preserving_upd (Universe Term Term Term Term) Term)
(declare-fun Prims.squash (Term) Term)
; v: a{p.refine v /\ compatible p x v}   -> v_new:     a       { p.refine v_new /\ compatible p y v_new /\         (forall (frame: a{composable p x frame}). {:pattern composable p x frame}             composable p y frame /\ (op p x frame == v ==> op p y frame == v_new)) }
(declare-fun Tm_arrow_e64b5bb03c41d368188b20cb09670a72 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_8157fde0532d9ef693c74298825c2165 (Universe Term Term Term) Term)
(declare-fun Tm_refine_bda0467d3cd9f0c6146626736bff2d1a (Universe Term Term Term Term Term) Term)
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
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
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
; Lemma: Pulse.Lib.PCM.Product.compatible_intro
;;; Fact-ids: Name Pulse.Lib.PCM.Product.compatible_intro; Namespace Pulse.Lib.PCM.Product
(assert
 (! (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.PCM.pcm @u0 @x2))
      (HasType @x5 (FStar.PCM.pcm @u1 @x3))
      (HasType @x6 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
      (HasType @x7 (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
      ;; def=Pulse.Lib.PCM.Product.fst(72,20-72,51); use=Pulse.Lib.PCM.Product.fst(72,20-72,51)
      (Valid
       ;; def=Pulse.Lib.PCM.Product.fst(72,20-72,51); use=Pulse.Lib.PCM.Product.fst(72,20-72,51)
       (FStar.PCM.compatible
        @u0
        @x2
        @x4
        (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x6)
        (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x7)))
      ;; def=Pulse.Lib.PCM.Product.fst(72,55-72,86); use=Pulse.Lib.PCM.Product.fst(72,55-72,86)
      (Valid
       ;; def=Pulse.Lib.PCM.Product.fst(72,55-72,86); use=Pulse.Lib.PCM.Product.fst(72,55-72,86)
       (FStar.PCM.compatible
        @u1
        @x3
        @x5
        (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x6)
        (FStar.Pervasives.Native.snd @u0 @u1 @x2 @x3 @x7))))
     ;; def=Pulse.Lib.PCM.Product.fst(73,19-73,52); use=Pulse.Lib.PCM.Product.fst(73,19-73,52)
     (Valid
      ;; def=Pulse.Lib.PCM.Product.fst(73,19-73,52); use=Pulse.Lib.PCM.Product.fst(73,19-73,52)
      (FStar.PCM.compatible
       (U_max @u1 @u0)
       (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)
       (Pulse.Lib.PCM.Product.pcm_prod @u0 @u1 @x2 @x3 @x4 @x5)
       @x6
       @x7)))
    :pattern
     ((FStar.PCM.compatible
       (U_max @u1 @u0)
       (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)
       (Pulse.Lib.PCM.Product.pcm_prod @u0 @u1 @x2 @x3 @x4 @x5)
       @x6
       @x7))
    :qid lemma_Pulse.Lib.PCM.Product.compatible_intro))
  :named lemma_Pulse.Lib.PCM.Product.compatible_intro))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.squash @x0) (Tm_type U_zero)))
    :pattern ((Prims.squash @x0))
    :qid typing_Prims.squash))
  :named typing_Prims.squash))
(push) ;; push{1
; universe local constant
(declare-fun uu___1020 () Universe)
; universe local constant
(declare-fun uu___1021 () Universe)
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
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_6c1788210f5d48456302701ff0cf6b5f))
  :named @kick_partial_app_6c1788210f5d48456302701ff0cf6b5f))
(declare-fun
 Tm_refine_d970eddb1dfde596d0b89bf2191a3cf7
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=Pulse.Lib.PCM.Product.fst(91,2-103,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_d970eddb1dfde596d0b89bf2191a3cf7 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_d970eddb1dfde596d0b89bf2191a3cf7 @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_d970eddb1dfde596d0b89bf2191a3cf7))
  :named refinement_kinding_Tm_refine_d970eddb1dfde596d0b89bf2191a3cf7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=Pulse.Lib.PCM.Product.fst(91,2-103,3)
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
     (HasTypeFuel @u0 @x1 (Tm_refine_d970eddb1dfde596d0b89bf2191a3cf7 @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
      ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.PCM.Product.fst(91,2-103,3)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.PCM.Product.fst(91,2-103,3)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_max @u2 @u3))
          (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
         (Pulse.Lib.PCM.Product.pcm_prod @u2 @u3 @x4 @x5 @x6 @x7))
        @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.PCM.Product.fst(91,2-103,3)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.PCM.Product.fst(91,2-103,3)
       (FStar.PCM.compatible
        (U_max @u2 @u3)
        (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
        (Pulse.Lib.PCM.Product.pcm_prod @u2 @u3 @x4 @x5 @x6 @x7)
        (FStar.Ghost.reveal (U_max @u2 @u3) (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5) @x8)
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d970eddb1dfde596d0b89bf2191a3cf7 @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_d970eddb1dfde596d0b89bf2191a3cf7))
  :named refinement_interpretation_Tm_refine_d970eddb1dfde596d0b89bf2191a3cf7))
; haseq for Tm_refine_d970eddb1dfde596d0b89bf2191a3cf7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=Pulse.Lib.PCM.Product.fst(91,2-103,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_d970eddb1dfde596d0b89bf2191a3cf7 @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_d970eddb1dfde596d0b89bf2191a3cf7 @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_d970eddb1dfde596d0b89bf2191a3cf7))
  :named haseqTm_refine_d970eddb1dfde596d0b89bf2191a3cf7))
(declare-fun
 Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce
 (Universe Universe Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type (U_max @u0 @u1))))
    :qid refinement_kinding_Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce))
  :named refinement_kinding_Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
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
     (HasTypeFuel @u0 @x1 (Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5))
      ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
       (FStar.PCM.composable
        (U_max @u2 @u3)
        (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
        (Pulse.Lib.PCM.Product.pcm_prod @u2 @u3 @x4 @x5 @x6 @x7)
        (FStar.Ghost.reveal (U_max @u2 @u3) (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5) @x8)
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce))
  :named refinement_interpretation_Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce))
; haseq for Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_max @u0 @u1)
       (Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_max @u0 @u1)
        (Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce))
  :named haseqTm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_f0d5714f42ca6230238bb776f0fdbafd))
  :named @kick_partial_app_f0d5714f42ca6230238bb776f0fdbafd))

(declare-fun Tm_refine_5c3faf8d22169047339745b9ce0daf6f (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_5c3faf8d22169047339745b9ce0daf6f @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_5c3faf8d22169047339745b9ce0daf6f @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_5c3faf8d22169047339745b9ce0daf6f))
  :named refinement_kinding_Tm_refine_5c3faf8d22169047339745b9ce0daf6f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5c3faf8d22169047339745b9ce0daf6f @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
       (FStar.PCM.composable
        @u2
        @x4
        @x5
        (FStar.Pervasives.Native.fst
         @u2
         @u3
         @x4
         @x6
         (FStar.Ghost.reveal (U_max @u2 @u3) (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x6) @x7))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_5c3faf8d22169047339745b9ce0daf6f @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_5c3faf8d22169047339745b9ce0daf6f))
  :named refinement_interpretation_Tm_refine_5c3faf8d22169047339745b9ce0daf6f))
; haseq for Tm_refine_5c3faf8d22169047339745b9ce0daf6f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_5c3faf8d22169047339745b9ce0daf6f @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_5c3faf8d22169047339745b9ce0daf6f @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_5c3faf8d22169047339745b9ce0daf6f))
  :named haseqTm_refine_5c3faf8d22169047339745b9ce0daf6f))
(declare-fun
 Tm_refine_4b9de87ccab8313f3361966f128a03e8
 (Universe Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_4b9de87ccab8313f3361966f128a03e8 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_4b9de87ccab8313f3361966f128a03e8 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4b9de87ccab8313f3361966f128a03e8))
  :named refinement_kinding_Tm_refine_4b9de87ccab8313f3361966f128a03e8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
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
      (Tm_refine_4b9de87ccab8313f3361966f128a03e8 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
      (Valid
       ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x4) @x5) @x1))
      ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
      (Valid
       ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
       (FStar.PCM.compatible @u2 @x4 @x5 (FStar.Pervasives.Native.fst @u2 @u3 @x4 @x6 @x7) @x1))
      ;; def=FStar.PCM.fst(161,4-163,53); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
      (forall ((@x10 Term))
       (! (implies
         (HasType @x10 (Tm_refine_5c3faf8d22169047339745b9ce0daf6f @u2 @u3 @x4 @x5 @x6 @x8))
         ;; def=FStar.PCM.fst(162,7-163,52); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
         (and
          ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
          (Valid
           ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
           (FStar.PCM.composable @u2 @x4 @x5 (FStar.Pervasives.Native.fst @u2 @u3 @x4 @x6 @x7) @x10))
          ;; def=FStar.PCM.fst(163,7-163,52); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
          (implies
           ;; def=FStar.PCM.fst(163,8-163,25); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
           (=
            (FStar.PCM.op
             @u2
             @x4
             @x5
             (FStar.Pervasives.Native.fst
              @u2
              @u3
              @x4
              @x6
              (FStar.Ghost.reveal
               (U_max @u2 @u3)
               (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x6)
               @x8))
             @x10)
            @x9)
           ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
           (= (FStar.PCM.op @u2 @x4 @x5 (FStar.Pervasives.Native.fst @u2 @u3 @x4 @x6 @x7) @x10) @x1))))
        :pattern
         ((FStar.PCM.composable
           @u2
           @x4
           @x5
           (FStar.Pervasives.Native.fst
            @u2
            @u3
            @x4
            @x6
            (FStar.Ghost.reveal (U_max @u2 @u3) (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x6) @x8))
           @x10))
        :qid refinement_interpretation_Tm_refine_4b9de87ccab8313f3361966f128a03e8.1))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_4b9de87ccab8313f3361966f128a03e8 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_4b9de87ccab8313f3361966f128a03e8))
  :named refinement_interpretation_Tm_refine_4b9de87ccab8313f3361966f128a03e8))
; haseq for Tm_refine_4b9de87ccab8313f3361966f128a03e8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u0 (Tm_refine_4b9de87ccab8313f3361966f128a03e8 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid
       (Prims.hasEq @u0 (Tm_refine_4b9de87ccab8313f3361966f128a03e8 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_4b9de87ccab8313f3361966f128a03e8))
  :named haseqTm_refine_4b9de87ccab8313f3361966f128a03e8))



; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_a4bc60d54a3d753d6c0e58f8ae489df3))
  :named @kick_partial_app_a4bc60d54a3d753d6c0e58f8ae489df3))

(declare-fun Tm_refine_d860d61a435fd6d61a7dc036ddd87bd9 (Universe Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_d860d61a435fd6d61a7dc036ddd87bd9 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_d860d61a435fd6d61a7dc036ddd87bd9 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d860d61a435fd6d61a7dc036ddd87bd9))
  :named refinement_kinding_Tm_refine_d860d61a435fd6d61a7dc036ddd87bd9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d860d61a435fd6d61a7dc036ddd87bd9 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
       (FStar.PCM.composable
        @u2
        @x4
        @x5
        (FStar.Pervasives.Native.snd
         @u3
         @u2
         @x6
         @x4
         (FStar.Ghost.reveal (U_max @u3 @u2) (FStar.Pervasives.Native.tuple2 @u3 @u2 @x6 @x4) @x7))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d860d61a435fd6d61a7dc036ddd87bd9 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_d860d61a435fd6d61a7dc036ddd87bd9))
  :named refinement_interpretation_Tm_refine_d860d61a435fd6d61a7dc036ddd87bd9))
; haseq for Tm_refine_d860d61a435fd6d61a7dc036ddd87bd9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d860d61a435fd6d61a7dc036ddd87bd9 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_d860d61a435fd6d61a7dc036ddd87bd9 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_d860d61a435fd6d61a7dc036ddd87bd9))
  :named haseqTm_refine_d860d61a435fd6d61a7dc036ddd87bd9))
(declare-fun
 Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9
 (Universe Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9))
  :named refinement_kinding_Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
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
      (Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 @x4)
      ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
      (Valid
       ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x4) @x5) @x1))
      ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
      (Valid
       ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
       (FStar.PCM.compatible @u2 @x4 @x5 (FStar.Pervasives.Native.snd @u3 @u2 @x6 @x4 @x7) @x1))
      ;; def=FStar.PCM.fst(161,4-163,53); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
      (forall ((@x10 Term))
       (! (implies
         (HasType @x10 (Tm_refine_d860d61a435fd6d61a7dc036ddd87bd9 @u2 @u3 @x4 @x5 @x6 @x8))
         ;; def=FStar.PCM.fst(162,7-163,52); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
         (and
          ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
          (Valid
           ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
           (FStar.PCM.composable @u2 @x4 @x5 (FStar.Pervasives.Native.snd @u3 @u2 @x6 @x4 @x7) @x10))
          ;; def=FStar.PCM.fst(163,7-163,52); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
          (implies
           ;; def=FStar.PCM.fst(163,8-163,25); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
           (=
            (FStar.PCM.op
             @u2
             @x4
             @x5
             (FStar.Pervasives.Native.snd
              @u3
              @u2
              @x6
              @x4
              (FStar.Ghost.reveal
               (U_max @u3 @u2)
               (FStar.Pervasives.Native.tuple2 @u3 @u2 @x6 @x4)
               @x8))
             @x10)
            @x9)
           ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
           (= (FStar.PCM.op @u2 @x4 @x5 (FStar.Pervasives.Native.snd @u3 @u2 @x6 @x4 @x7) @x10) @x1))))
        :pattern
         ((FStar.PCM.composable
           @u2
           @x4
           @x5
           (FStar.Pervasives.Native.snd
            @u3
            @u2
            @x6
            @x4
            (FStar.Ghost.reveal (U_max @u3 @u2) (FStar.Pervasives.Native.tuple2 @u3 @u2 @x6 @x4) @x8))
           @x10))
        :qid refinement_interpretation_Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9.1))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9))
  :named refinement_interpretation_Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9))
; haseq for Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u0 (Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq @u0 @x2)))
    :pattern
     ((Valid
       (Prims.hasEq @u0 (Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_146ad58b3f4c1350a0edcdf0876f89e9))
  :named haseqTm_refine_146ad58b3f4c1350a0edcdf0876f89e9))



(declare-fun
 Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456
 (Universe Universe Term Term Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(95,6-99,23); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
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
   (! (HasType
     (Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456))
  :named refinement_kinding_Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(95,6-99,23); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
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
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456
       @u2
       @u3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
      (not
       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
       (and
        ;; def=Pulse.Lib.PCM.Product.fst(95,22-95,62); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
        (Valid
         ;; def=Pulse.Lib.PCM.Product.fst(95,22-95,62); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
         (FStar.PCM.composable
          (U_max @u2 @u3)
          (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
          (Pulse.Lib.PCM.Product.pcm_prod @u2 @u3 @x4 @x5 @x6 @x7)
          (FStar.Ghost.reveal (U_max @u2 @u3) (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5) @x8)
          @x9))
        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
        (forall ((@x14 Term))
         (! (implies
           (and
            (HasType @x14 Prims.unit)
            ;; def=Pulse.Lib.PCM.Product.fst(97,15-97,55); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
            (Valid
             ;; def=Pulse.Lib.PCM.Product.fst(97,15-97,55); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
             (FStar.PCM.composable
              (U_max @u2 @u3)
              (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
              (Pulse.Lib.PCM.Product.pcm_prod @u2 @u3 @x4 @x5 @x6 @x7)
              @x10
              @x9))
            ;; def=Pulse.Lib.PCM.Product.fst(98,15-98,103); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
            (implies
             ;; def=Pulse.Lib.PCM.Product.fst(98,16-98,60); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
             (=
              (FStar.PCM.op
               (U_max @u2 @u3)
               (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
               (Pulse.Lib.PCM.Product.pcm_prod @u2 @u3 @x4 @x5 @x6 @x7)
               (FStar.Ghost.reveal
                (U_max @u2 @u3)
                (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
                @x8)
               @x9)
              (FStar.Pervasives.Native.Mktuple2 @u2 @u3 @x4 @x5 @x11 @x12))
             ;; def=Pulse.Lib.PCM.Product.fst(98,65-98,102); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
             (=
              (FStar.PCM.op
               (U_max @u2 @u3)
               (FStar.Pervasives.Native.tuple2 @u2 @u3 @x4 @x5)
               (Pulse.Lib.PCM.Product.pcm_prod @u2 @u3 @x4 @x5 @x6 @x7)
               @x10
               @x9)
              @x13)))
           ;; def=Prims.fst(588,86-588,93); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
           (not
            ;; def=Prims.fst(588,86-588,93); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
            (= @x14 @x1)))
          :qid refinement_interpretation_Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456.1))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456
        @u2
        @u3
        @x4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13)))
    :qid refinement_interpretation_Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456))
  :named refinement_interpretation_Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456))
; haseq for Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(95,6-99,23); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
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
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456
         @u0
         @u1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11))))
    :qid haseqTm_refine_bd1ae7195fcc3f6cc9e75f10209de456))
  :named haseqTm_refine_bd1ae7195fcc3f6cc9e75f10209de456))
; frame: a & b   -> Lemma (requires PCM.composable (pcm_prod pa pb) p1 frame)       (ensures         PCM.composable (pcm_prod pa pb) p2 frame /\         (PCM.op (pcm_prod pa pb) p1 frame == (b, b) ==>           PCM.op (pcm_prod pa pb) p2 frame == any_result))       [SMTPat ()]
(declare-fun
 Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00
 (Universe Universe Term Term Term Term Term Term Term Term Term)
 Term)
; kinding_Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(94,17-99,23); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@u0 Universe)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (HasType
     (Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
     (Tm_type (U_max @u0 @u1)))
    :pattern
     ((HasType
       (Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)
       (Tm_type (U_max @u0 @u1))))
    :qid kinding_Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00))
  :named kinding_Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(94,17-99,23); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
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
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11 @x12)))
    :qid Pulse.Lib.PCM.Product_pre_typing_Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00))
  :named Pulse.Lib.PCM.Product_pre_typing_Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00))
; interpretation_Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.PCM.Product.fst(94,17-99,23); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term)
     (@x11 Term))
   (! (iff
     (HasTypeZ
      @x0
      (Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11))
     (and
      ;; def=Pulse.Lib.PCM.Product.fst(94,17-99,23); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
      (forall ((@x12 Term))
       (! (implies
         (and
          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
          (Valid
           ;; def=Pulse.Lib.PCM.Product.fst(95,22-95,62); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
           (FStar.PCM.composable
            (U_max @u1 @u2)
            (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)
            (Pulse.Lib.PCM.Product.pcm_prod @u1 @u2 @x3 @x4 @x5 @x6)
            (FStar.Ghost.reveal (U_max @u1 @u2) (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4) @x7)
            @x12))
          (HasType @x12 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
         (HasType
          (ApplyTT @x0 @x12)
          (Tm_refine_bd1ae7195fcc3f6cc9e75f10209de456
           @u1
           @u2
           @x3
           @x4
           @x5
           @x6
           @x7
           @x12
           @x8
           @x9
           @x10
           @x11)))
        :pattern ((ApplyTT @x0 @x12))
        :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ
       @x0
       (Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10 @x11)))
    :qid Pulse.Lib.PCM.Product_interpretation_Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00))
  :named Pulse.Lib.PCM.Product_interpretation_Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00))


; Encoding query formula : forall (a: Type)
;   (b: Type)
;   (pa: FStar.PCM.pcm a)
;   (pb: FStar.PCM.pcm b)
;   (p1: FStar.Ghost.erased (a & b))
;   (p2: a & b)
;   (fp_upd_a:
;   FStar.PCM.frame_preserving_upd pa
;     (FStar.Pervasives.Native.fst p1)
;     (FStar.Pervasives.Native.fst p2))
;   (fp_upd_b:
;   FStar.PCM.frame_preserving_upd pb
;     (FStar.Pervasives.Native.snd p1)
;     (FStar.Pervasives.Native.snd p2)).
;   (* - Could not prove post-condition *)
;   forall (_:
;     v:
;     (a & b)
;       { (Pulse.Lib.PCM.Product.pcm_prod pa pb).refine v /\
;         FStar.PCM.compatible (Pulse.Lib.PCM.Product.pcm_prod pa pb) p1 v }).
;     (* - Could not prove post-condition *)
;     (forall (v_new: a & b).
;         (Pulse.Lib.PCM.Product.pcm_prod pa pb).refine v_new /\
;         FStar.PCM.compatible (Pulse.Lib.PCM.Product.pcm_prod pa pb) p2 v_new ==>
;         (forall (frame:
;             (a & b){FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod pa pb) p1 frame}).
;             FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod pa pb) p2 frame ==>
;             FStar.PCM.op (Pulse.Lib.PCM.Product.pcm_prod pa pb) p1 frame == _ ==>
;             FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod pa pb) p1 frame ==>
;             FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod pa pb) p2 frame)) /\
;     (forall (b: a) (b: b).
;         _ == (b, b) ==>
;         (forall (b: FStar.PCM.pcm (a & b)).
;             Pulse.Lib.PCM.Product.pcm_prod pa pb == b ==>
;             pa.refine b /\ FStar.PCM.compatible pa (FStar.Pervasives.Native.fst p1) b /\
;             (forall (any_result: a).
;                 b == any_result ==>
;                 (forall (any_result:
;                     v_new:
;                     a
;                       { pa.refine v_new /\
;                         FStar.PCM.compatible pa (FStar.Pervasives.Native.fst p2) v_new /\
;                         (forall (frame:
;                             a{FStar.PCM.composable pa (FStar.Pervasives.Native.fst p1) frame}).
;                             {:pattern
;                             FStar.PCM.composable pa (FStar.Pervasives.Native.fst p1) frame}
;                             FStar.PCM.composable pa (FStar.Pervasives.Native.fst p2) frame /\
;                             (FStar.PCM.op pa (FStar.Pervasives.Native.fst p1) frame == b ==>
;                               FStar.PCM.op pa (FStar.Pervasives.Native.fst p2) frame == v_new)) }).
;                     fp_upd_a b == any_result ==>
;                     (forall (return_val:
;                         v_new:
;                         a
;                           { pa.refine v_new /\
;                             FStar.PCM.compatible pa (FStar.Pervasives.Native.fst p2) v_new /\
;                             (forall (frame:
;                                 a{FStar.PCM.composable pa (FStar.Pervasives.Native.fst p1) frame}).
;                                 {:pattern
;                                 FStar.PCM.composable pa (FStar.Pervasives.Native.fst p1) frame}
;                                 FStar.PCM.composable pa (FStar.Pervasives.Native.fst p2) frame /\
;                                 (FStar.PCM.op pa (FStar.Pervasives.Native.fst p1) frame == b ==>
;                                   FStar.PCM.op pa (FStar.Pervasives.Native.fst p2) frame == v_new))
;                           }).
;                         return_val == fp_upd_a b ==>
;                         fp_upd_a b == return_val ==>
;                         pb.refine b /\ FStar.PCM.compatible pb (FStar.Pervasives.Native.snd p1) b /\
;                         (forall (any_result: b).
;                             b == any_result ==>
;                             (forall (any_result:
;                                 v_new:
;                                 b
;                                   { pb.refine v_new /\
;                                     FStar.PCM.compatible pb (FStar.Pervasives.Native.snd p2) v_new /\
;                                     (forall (frame:
;                                         b
;                                           { FStar.PCM.composable pb
;                                               (FStar.Pervasives.Native.snd p1)
;                                               frame }).
;                                         {:pattern
; 
;                                           FStar.PCM.composable pb
;                                             (FStar.Pervasives.Native.snd p1)
;                                             frame}
;                                         FStar.PCM.composable pb
;                                           (FStar.Pervasives.Native.snd p2)
;                                           frame /\
;                                         (FStar.PCM.op pb (FStar.Pervasives.Native.snd p1) frame == b ==>
;                                           FStar.PCM.op pb (FStar.Pervasives.Native.snd p2) frame ==
;                                           v_new)) }).
;                                 fp_upd_b b == any_result ==>
;                                 (forall (return_val:
;                                     v_new:
;                                     b
;                                       { pb.refine v_new /\
;                                         FStar.PCM.compatible pb
;                                           (FStar.Pervasives.Native.snd p2)
;                                           v_new /\
;                                         (forall (frame:
;                                             b
;                                               { FStar.PCM.composable pb
;                                                   (FStar.Pervasives.Native.snd p1)
;                                                   frame }).
;                                             {:pattern
; 
;                                               FStar.PCM.composable pb
;                                                 (FStar.Pervasives.Native.snd p1)
;                                                 frame}
;                                             FStar.PCM.composable pb
;                                               (FStar.Pervasives.Native.snd p2)
;                                               frame /\
;                                             (FStar.PCM.op pb (FStar.Pervasives.Native.snd p1) frame ==
;                                               b ==>
;                                               FStar.PCM.op pb (FStar.Pervasives.Native.snd p2) frame ==
;                                               v_new)) }).
;                                     return_val == fp_upd_b b ==>
;                                     fp_upd_b b == return_val ==>
;                                     (forall (any_result: a & b).
;                                         (fp_upd_a b, fp_upd_b b) == any_result ==>
;                                         (forall (frame: a & b)
;                                             (_:
;                                             Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                       pa
;                                                       pb)
;                                                   p1
;                                                   frame)).
;                                             (* - Could not prove post-condition *)
;                                             FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod pa
;                                                   pb)
;                                               p2
;                                               frame ==>
;                                             (forall (any_result: a & b).
;                                                 p1 == any_result ==>
;                                                 FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                       pa
;                                                       pb)
;                                                   p1
;                                                   frame) /\
;                                             (FStar.PCM.op (Pulse.Lib.PCM.Product.pcm_prod pa pb)
;                                                 p1
;                                                 frame ==
;                                               (b,
;                                               b) ==>
;                                               FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod pa
;                                                     pb)
;                                                 p2
;                                                 frame)) /\
;                                         (forall (frame: a & b).
;                                             (forall (_:
;                                                 Prims.squash (FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                           pa
;                                                           pb)
;                                                       p1
;                                                       frame)).
;                                                 (* - Could not prove post-condition *)
;                                                 FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                       pa
;                                                       pb)
;                                                   p2
;                                                   frame ==>
;                                                 (forall (any_result: a & b).
;                                                     p1 == any_result ==>
;                                                     FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                           pa
;                                                           pb)
;                                                       p1
;                                                       frame) /\
;                                                 (FStar.PCM.op (Pulse.Lib.PCM.Product.pcm_prod pa pb)
;                                                     p1
;                                                     frame ==
;                                                   (b,
;                                                   b) ==>
;                                                   FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                         pa
;                                                         pb)
;                                                     p2
;                                                     frame)) /\
;                                             (forall (p: Prims.pure_post Prims.unit).
;                                                 FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                       pa
;                                                       pb)
;                                                   p1
;                                                   frame /\
;                                                 (forall (pure_result: Prims.unit).
;                                                     FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                           pa
;                                                           pb)
;                                                       p2
;                                                       frame /\
;                                                     (FStar.PCM.op (Pulse.Lib.PCM.Product.pcm_prod pa
;                                                             pb)
;                                                         p1
;                                                         frame ==
;                                                       (b,
;                                                       b) ==>
;                                                       FStar.PCM.op (Pulse.Lib.PCM.Product.pcm_prod pa
;                                                             pb)
;                                                         p2
;                                                         frame ==
;                                                       any_result) ==>
;                                                     p pure_result) ==>
;                                                 (forall (return_val: Type).
;                                                     return_val == a & b ==>
;                                                     (forall (any_result: FStar.Ghost.erased (a & b))
;                                                       .
;                                                         p1 == any_result ==>
;                                                         (forall (any_result: a & b).
;                                                             p1 == any_result ==>
;                                                             (forall (any_result: a).
;                                                                 FStar.Pervasives.Native.fst p1 ==
;                                                                 any_result ==>
;                                                                 (forall (any_result: Prims.prop).
;                                                                     FStar.PCM.composable pa
;                                                                       (FStar.Pervasives.Native.fst p1
;                                                                         )
;                                                                       (FStar.Pervasives.Native.fst frame
;                                                                         ) ==
;                                                                     any_result ==>
;                                                                     FStar.PCM.composable pa
;                                                                       (FStar.Pervasives.Native.fst p1
;                                                                         )
;                                                                       (FStar.Pervasives.Native.fst frame
;                                                                         ) /\
;                                                                     (forall (pure_result:
;                                                                         Prims.unit).
;                                                                         FStar.PCM.composable pa
;                                                                           (FStar.Pervasives.Native.fst
;                                                                               p1)
;                                                                           (FStar.Pervasives.Native.fst
;                                                                               frame) ==>
;                                                                         (forall (return_val: Type).
;                                                                             return_val == a & b ==>
;                                                                             (forall (any_result:
;                                                                                 FStar.Ghost.erased (a &
;                                                                                     b)).
;                                                                                 p1 == any_result ==>
;                                                                                 (forall (any_result:
;                                                                                     a & b).
;                                                                                     p1 == any_result ==>
;                                                                                     (forall (any_result:
;                                                                                         b).
;                                                                                         FStar.Pervasives.Native.snd
;                                                                                           p1 ==
;                                                                                         any_result ==>
;                                                                                         (forall (any_result:
;                                                                                             Prims.prop)
;                                                                                           .
;                                                                                             FStar.PCM.composable
;                                                                                               pb
;                                                                                               (FStar.Pervasives.Native.snd
;                                                                                                   p1
;                                                                                               )
;                                                                                               (FStar.Pervasives.Native.snd
;                                                                                                   frame
;                                                                                                 ) ==
;                                                                                             any_result ==>
;                                                                                             FStar.PCM.composable
;                                                                                               pb
;                                                                                               (FStar.Pervasives.Native.snd
;                                                                                                   p1
;                                                                                               )
;                                                                                               (FStar.Pervasives.Native.snd
;                                                                                                   frame
;                                                                                                 ) /\
;                                                                                             (forall (pure_result:
;                                                                                                 Prims.unit)
;                                                                                               .
;                                                                                                 FStar.PCM.composable
;                                                                                                   pb
;                                                                                                   (FStar.Pervasives.Native.snd
;                                                                                                       p1
; 
;                                                                                                   )
;                                                                                                   (FStar.Pervasives.Native.snd
;                                                                                                       frame
; 
;                                                                                                   ) ==>
;                                                                                                 p pure_result
;                                                                                                 ))))
;                                                                             )))))))))) /\
;                                         (forall (any_result:
;                                             (frame: a & b
;                                                 -> FStar.Pervasives.Lemma
;                                                     (requires
;                                                       FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                             pa
;                                                             pb)
;                                                         p1
;                                                         frame)
;                                                     (ensures
;                                                       FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                             pa
;                                                             pb)
;                                                         p2
;                                                         frame /\
;                                                       (FStar.PCM.op (Pulse.Lib.PCM.Product.pcm_prod pa
;                                                               pb)
;                                                           p1
;                                                           frame ==
;                                                         (b,
;                                                         b) ==>
;                                                         FStar.PCM.op (Pulse.Lib.PCM.Product.pcm_prod
;                                                               pa
;                                                               pb)
;                                                           p2
;                                                           frame ==
;                                                         any_result))
;                                                     [SMTPat ()])).
;                                             (forall (frame: a & b). {:pattern ()}
;                                                 FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                       pa
;                                                       pb)
;                                                   p1
;                                                   frame ==>
;                                                 FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                       pa
;                                                       pb)
;                                                   p2
;                                                   frame /\
;                                                 (FStar.PCM.op (Pulse.Lib.PCM.Product.pcm_prod pa pb)
;                                                     p1
;                                                     frame ==
;                                                   (b,
;                                                   b) ==>
;                                                   FStar.PCM.op (Pulse.Lib.PCM.Product.pcm_prod pa pb
;                                                     )
;                                                     p2
;                                                     frame ==
;                                                   any_result)) ==>
;                                             (Pulse.Lib.PCM.Product.pcm_prod pa pb).refine any_result /\
;                                             FStar.PCM.compatible (Pulse.Lib.PCM.Product.pcm_prod pa
;                                                   pb)
;                                               p2
;                                               any_result /\
;                                             (forall (frame:
;                                                 (a & b)
;                                                   { FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                           pa
;                                                           pb)
;                                                       p1
;                                                       frame }).
;                                                 {:pattern
; 
;                                                   FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                         pa
;                                                         pb)
;                                                     p1
;                                                     frame}
;                                                 FStar.PCM.composable (Pulse.Lib.PCM.Product.pcm_prod
;                                                       pa
;                                                       pb)
;                                                   p2
;                                                   frame /\
;                                                 (FStar.PCM.op (Pulse.Lib.PCM.Product.pcm_prod pa pb)
;                                                     p1
;                                                     frame ==
;                                                   _ ==>
;                                                   FStar.PCM.op (Pulse.Lib.PCM.Product.pcm_prod pa pb
;                                                     )
;                                                     p2
;                                                     frame ==
;                                                   any_result))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let mk_frame_preserving_upd’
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
       (HasType @x0 (Tm_type uu___1020))
       (HasType @x1 (Tm_type uu___1021))
       (HasType @x2 (FStar.PCM.pcm uu___1020 @x0))
       (HasType @x3 (FStar.PCM.pcm uu___1021 @x1))
       (HasType
        @x4
        (FStar.Ghost.erased
         (U_max uu___1020 uu___1021)
         (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1)))
       (HasType @x5 (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1))
       (HasType
        @x6
        (FStar.PCM.frame_preserving_upd
         uu___1020
         @x0
         @x2
         (FStar.Pervasives.Native.fst
          uu___1020
          uu___1021
          @x0
          @x1
          (FStar.Ghost.reveal
           (U_max uu___1020 uu___1021)
           (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1)
           @x4))
         (FStar.Pervasives.Native.fst uu___1020 uu___1021 @x0 @x1 @x5)))
       (HasType
        @x7
        (FStar.PCM.frame_preserving_upd
         uu___1021
         @x1
         @x3
         (FStar.Pervasives.Native.snd
          uu___1020
          uu___1021
          @x0
          @x1
          (FStar.Ghost.reveal
           (U_max uu___1020 uu___1021)
           (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1)
           @x4))
         (FStar.Pervasives.Native.snd uu___1020 uu___1021 @x0 @x1 @x5))))
      ;; def=Pulse.Lib.PCM.Product.fst(91,2-103,3); use=Pulse.Lib.PCM.Product.fst(91,2-103,3)
      (forall ((@x8 Term))
       (! (implies
         (HasType
          @x8
          (Tm_refine_d970eddb1dfde596d0b89bf2191a3cf7 uu___1020 uu___1021 @x0 @x1 @x2 @x3 @x4))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
         (and
          ;; def=Pulse.Lib.PCM.Product.fst(91,17-103,3); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
          (forall ((@x9 Term))
           (! (implies
             (and
              (HasType @x9 (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1))
              ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
              (Valid
               ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_max uu___1020 uu___1021))
                  (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1))
                 (Pulse.Lib.PCM.Product.pcm_prod uu___1020 uu___1021 @x0 @x1 @x2 @x3))
                @x9))
              ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
              (Valid
               ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
               (FStar.PCM.compatible
                (U_max uu___1020 uu___1021)
                (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1)
                (Pulse.Lib.PCM.Product.pcm_prod uu___1020 uu___1021 @x0 @x1 @x2 @x3)
                @x5
                @x9)))
             ;; def=FStar.PCM.fst(159,4-163,53); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
             (forall ((@x10 Term))
              (! (implies
                (and
                 (HasType
                  @x10
                  (Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce
                   uu___1020
                   uu___1021
                   @x0
                   @x1
                   @x2
                   @x3
                   @x4))
                 ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                 (Valid
                  ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                  (FStar.PCM.composable
                   (U_max uu___1020 uu___1021)
                   (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1)
                   (Pulse.Lib.PCM.Product.pcm_prod uu___1020 uu___1021 @x0 @x1 @x2 @x3)
                   @x5
                   @x10))
                 ;; def=FStar.PCM.fst(163,8-163,25); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                 (=
                  (FStar.PCM.op
                   (U_max uu___1020 uu___1021)
                   (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1)
                   (Pulse.Lib.PCM.Product.pcm_prod uu___1020 uu___1021 @x0 @x1 @x2 @x3)
                   (FStar.Ghost.reveal
                    (U_max uu___1020 uu___1021)
                    (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1)
                    @x4)
                   @x10)
                  @x8)
                 ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                 (Valid
                  ;; def=FStar.PCM.fst(161,21-161,41); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                  (FStar.PCM.composable
                   (U_max uu___1020 uu___1021)
                   (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1)
                   (Pulse.Lib.PCM.Product.pcm_prod uu___1020 uu___1021 @x0 @x1 @x2 @x3)
                   (FStar.Ghost.reveal
                    (U_max uu___1020 uu___1021)
                    (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1)
                    @x4)
                   @x10)))
                ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(163,37-163,42)
                (or
                 label_1
                 ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                 (Valid
                  ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                  (FStar.PCM.composable
                   (U_max uu___1020 uu___1021)
                   (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1)
                   (Pulse.Lib.PCM.Product.pcm_prod uu___1020 uu___1021 @x0 @x1 @x2 @x3)
                   @x5
                   @x10))))
               :qid @query.3)))
            :qid @query.2))
          ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
          (forall ((@x9 Term))
           (! (implies
             (HasType @x9 @x0)
             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
             (forall ((@x10 Term))
              (! (implies
                (and
                 (HasType @x10 @x1)
                 ;; def=Pulse.Lib.PCM.Product.fst(91,7-91,13); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                 (= @x8 (FStar.Pervasives.Native.Mktuple2 uu___1020 uu___1021 @x0 @x1 @x9 @x10)))
                ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                (forall ((@x11 Term))
                 (! (implies
                   (and
                    (HasType
                     @x11
                     (FStar.PCM.pcm
                      (U_max uu___1020 uu___1021)
                      (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1)))
                    ;; def=Pulse.Lib.PCM.Product.fst(92,6-92,24); use=Pulse.Lib.PCM.Product.fst(92,6-92,24)
                    (= (Pulse.Lib.PCM.Product.pcm_prod uu___1020 uu___1021 @x0 @x1 @x2 @x3) @x11))
                   ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                   (and
                    ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.PCM.Product.fst(93,19-93,21)
                    (or
                     label_2
                     ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.PCM.Product.fst(93,19-93,21)
                     (Valid
                      ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.PCM.Product.fst(93,19-93,21)
                      (ApplyTT
                       (ApplyTT
                        (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok uu___1020) @x0)
                        @x2)
                       @x9)))
                    ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.PCM.Product.fst(93,19-93,21)
                    (or
                     label_3
                     ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.PCM.Product.fst(93,19-93,21)
                     (Valid
                      ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.PCM.Product.fst(93,19-93,21)
                      (FStar.PCM.compatible
                       uu___1020
                       @x0
                       @x2
                       (FStar.Pervasives.Native.fst
                        uu___1020
                        uu___1021
                        @x0
                        @x1
                        (FStar.Ghost.reveal
                         (U_max uu___1020 uu___1021)
                         (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1)
                         @x4))
                       @x9)))
                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                    (forall ((@x12 Term))
                     (! (implies
                       (and
                        (HasType @x12 @x0)
                        ;; def=FStar.PCM.fst(154,2-154,3); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                        (= @x9 @x12))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                       (forall ((@x13 Term))
                        (! (implies
                          (and
                           (HasType
                            @x13
                            (Tm_refine_4b9de87ccab8313f3361966f128a03e8
                             uu___1020
                             uu___1021
                             @x0
                             @x2
                             @x1
                             @x5
                             @x4
                             @x9))
                           ;; def=FStar.PCM.fst(158,2-163,54); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                           (= (ApplyTT @x6 @x9) @x13))
                          ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                          (forall ((@x14 Term))
                           (! (implies
                             (and
                              (HasType
                               @x14
                               (Tm_refine_4b9de87ccab8313f3361966f128a03e8
                                uu___1020
                                uu___1021
                                @x0
                                @x2
                                @x1
                                @x5
                                @x4
                                @x9))
                              ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                              (= @x14 (ApplyTT @x6 @x9))
                              ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                              (= (ApplyTT @x6 @x9) @x14))
                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                             (and
                              ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.PCM.Product.fst(93,32-93,34)
                              (or
                               label_4
                               ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.PCM.Product.fst(93,32-93,34)
                               (Valid
                                ;; def=FStar.PCM.fst(155,4-155,14); use=Pulse.Lib.PCM.Product.fst(93,32-93,34)
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok uu___1021) @x1)
                                  @x3)
                                 @x10)))
                              ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.PCM.Product.fst(93,32-93,34)
                              (or
                               label_5
                               ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.PCM.Product.fst(93,32-93,34)
                               (Valid
                                ;; def=FStar.PCM.fst(156,4-156,20); use=Pulse.Lib.PCM.Product.fst(93,32-93,34)
                                (FStar.PCM.compatible
                                 uu___1021
                                 @x1
                                 @x3
                                 (FStar.Pervasives.Native.snd
                                  uu___1020
                                  uu___1021
                                  @x0
                                  @x1
                                  (FStar.Ghost.reveal
                                   (U_max uu___1020 uu___1021)
                                   (FStar.Pervasives.Native.tuple2 uu___1020 uu___1021 @x0 @x1)
                                   @x4))
                                 @x10)))
                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                              (forall ((@x15 Term))
                               (! (implies
                                 (and
                                  (HasType @x15 @x1)
                                  ;; def=FStar.PCM.fst(154,2-154,3); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                                  (= @x10 @x15))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                                 (forall ((@x16 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x16
                                      (Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9
                                       uu___1021
                                       uu___1020
                                       @x1
                                       @x3
                                       @x0
                                       @x5
                                       @x4
                                       @x10))
                                     ;; def=FStar.PCM.fst(158,2-163,54); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                                     (= (ApplyTT @x7 @x10) @x16))
                                    ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                                    (forall ((@x17 Term))
                                     (! (implies
                                       (and
                                        (HasType
                                         @x17
                                         (Tm_refine_146ad58b3f4c1350a0edcdf0876f89e9
                                          uu___1021
                                          uu___1020
                                          @x1
                                          @x3
                                          @x0
                                          @x5
                                          @x4
                                          @x10))
                                        ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                                        (= @x17 (ApplyTT @x7 @x10))
                                        ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                                        (= (ApplyTT @x7 @x10) @x17))
                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                                       (forall ((@x18 Term))
                                        (! (implies
                                          (and
                                           (HasType
                                            @x18
                                            (FStar.Pervasives.Native.tuple2
                                             uu___1020
                                             uu___1021
                                             @x0
                                             @x1))
                                           ;; def=Pulse.Lib.PCM.Product.fst(93,6-93,21); use=Pulse.Lib.PCM.Product.fst(93,6-93,21)
                                           (=
                                            (FStar.Pervasives.Native.Mktuple2
                                             uu___1020
                                             uu___1021
                                             @x0
                                             @x1
                                             (ApplyTT @x6 @x9)
                                             (ApplyTT @x7 @x10))
                                            @x18))
                                          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                                          (and
                                           ;; def=Pulse.Lib.PCM.Product.fst(93,37-103,3); use=Pulse.Lib.PCM.Product.fst(93,37-103,3)
                                           (forall ((@x19 Term) (@x20 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x19
                                                (FStar.Pervasives.Native.tuple2
                                                 uu___1020
                                                 uu___1021
                                                 @x0
                                                 @x1))
                                               (HasType
                                                @x20
                                                (Prims.squash
                                                 (FStar.PCM.composable
                                                  (U_max uu___1020 uu___1021)
                                                  (FStar.Pervasives.Native.tuple2
                                                   uu___1020
                                                   uu___1021
                                                   @x0
                                                   @x1)
                                                  (Pulse.Lib.PCM.Product.pcm_prod
                                                   uu___1020
                                                   uu___1021
                                                   @x0
                                                   @x1
                                                   @x2
                                                   @x3)
                                                  (FStar.Ghost.reveal
                                                   (U_max uu___1020 uu___1021)
                                                   (FStar.Pervasives.Native.tuple2
                                                    uu___1020
                                                    uu___1021
                                                    @x0
                                                    @x1)
                                                   @x4)
                                                  @x19)))
                                               ;; def=Pulse.Lib.PCM.Product.fst(97,15-97,55); use=Pulse.Lib.PCM.Product.fst(97,15-97,55)
                                               (Valid
                                                ;; def=Pulse.Lib.PCM.Product.fst(97,15-97,55); use=Pulse.Lib.PCM.Product.fst(97,15-97,55)
                                                (FStar.PCM.composable
                                                 (U_max uu___1020 uu___1021)
                                                 (FStar.Pervasives.Native.tuple2
                                                  uu___1020
                                                  uu___1021
                                                  @x0
                                                  @x1)
                                                 (Pulse.Lib.PCM.Product.pcm_prod
                                                  uu___1020
                                                  uu___1021
                                                  @x0
                                                  @x1
                                                  @x2
                                                  @x3)
                                                 @x5
                                                 @x19)))
                                              ;; def=Pulse.Lib.PCM.Product.fst(94,11-98,60); use=Pulse.Lib.PCM.Product.fst(98,15-98,103)
                                              (and
                                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(98,15-98,103)
                                               (forall ((@x21 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x21
                                                    (FStar.Pervasives.Native.tuple2
                                                     uu___1020
                                                     uu___1021
                                                     @x0
                                                     @x1))
                                                   ;; def=FStar.PCM.fst(85,33-85,34); use=Pulse.Lib.PCM.Product.fst(98,15-98,103)
                                                   (=
                                                    (FStar.Ghost.reveal
                                                     (U_max uu___1020 uu___1021)
                                                     (FStar.Pervasives.Native.tuple2
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1)
                                                     @x4)
                                                    @x21))
                                                  ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(98,43-98,48)
                                                  (or
                                                   label_6
                                                   ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(98,43-98,48)
                                                   (Valid
                                                    ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(98,43-98,48)
                                                    (FStar.PCM.composable
                                                     (U_max uu___1020 uu___1021)
                                                     (FStar.Pervasives.Native.tuple2
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1)
                                                     (Pulse.Lib.PCM.Product.pcm_prod
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1
                                                      @x2
                                                      @x3)
                                                     (FStar.Ghost.reveal
                                                      (U_max uu___1020 uu___1021)
                                                      (FStar.Pervasives.Native.tuple2
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1)
                                                      @x4)
                                                     @x19))))
                                                 :qid @query.15))
                                               (implies
                                                ;; def=Pulse.Lib.PCM.Product.fst(98,16-98,60); use=Pulse.Lib.PCM.Product.fst(98,16-98,60)
                                                (=
                                                 (FStar.PCM.op
                                                  (U_max uu___1020 uu___1021)
                                                  (FStar.Pervasives.Native.tuple2
                                                   uu___1020
                                                   uu___1021
                                                   @x0
                                                   @x1)
                                                  (Pulse.Lib.PCM.Product.pcm_prod
                                                   uu___1020
                                                   uu___1021
                                                   @x0
                                                   @x1
                                                   @x2
                                                   @x3)
                                                  (FStar.Ghost.reveal
                                                   (U_max uu___1020 uu___1021)
                                                   (FStar.Pervasives.Native.tuple2
                                                    uu___1020
                                                    uu___1021
                                                    @x0
                                                    @x1)
                                                   @x4)
                                                  @x19)
                                                 (FStar.Pervasives.Native.Mktuple2
                                                  uu___1020
                                                  uu___1021
                                                  @x0
                                                  @x1
                                                  @x9
                                                  @x10))
                                                ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(98,92-98,97)
                                                (or
                                                 label_7
                                                 ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(98,92-98,97)
                                                 (Valid
                                                  ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(98,92-98,97)
                                                  (FStar.PCM.composable
                                                   (U_max uu___1020 uu___1021)
                                                   (FStar.Pervasives.Native.tuple2
                                                    uu___1020
                                                    uu___1021
                                                    @x0
                                                    @x1)
                                                   (Pulse.Lib.PCM.Product.pcm_prod
                                                    uu___1020
                                                    uu___1021
                                                    @x0
                                                    @x1
                                                    @x2
                                                    @x3)
                                                   @x5
                                                   @x19))))))
                                             :qid @query.14))
                                           ;; def=Pulse.Lib.PCM.Product.fst(91,17-103,3); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                                           (forall ((@x19 Term))
                                            (! (implies
                                              (HasType
                                               @x19
                                               (FStar.Pervasives.Native.tuple2
                                                uu___1020
                                                uu___1021
                                                @x0
                                                @x1))
                                              ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                                              (and
                                               ;; def=Pulse.Lib.PCM.Product.fst(100,4-101,62); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                               (forall ((@x20 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x20
                                                    (Prims.squash
                                                     (FStar.PCM.composable
                                                      (U_max uu___1020 uu___1021)
                                                      (FStar.Pervasives.Native.tuple2
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1)
                                                      (Pulse.Lib.PCM.Product.pcm_prod
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1
                                                       @x2
                                                       @x3)
                                                      (FStar.Ghost.reveal
                                                       (U_max uu___1020 uu___1021)
                                                       (FStar.Pervasives.Native.tuple2
                                                        uu___1020
                                                        uu___1021
                                                        @x0
                                                        @x1)
                                                       @x4)
                                                      @x19)))
                                                   ;; def=Pulse.Lib.PCM.Product.fst(97,15-97,55); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                   (Valid
                                                    ;; def=Pulse.Lib.PCM.Product.fst(97,15-97,55); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                    (FStar.PCM.composable
                                                     (U_max uu___1020 uu___1021)
                                                     (FStar.Pervasives.Native.tuple2
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1)
                                                     (Pulse.Lib.PCM.Product.pcm_prod
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1
                                                      @x2
                                                      @x3)
                                                     @x5
                                                     @x19)))
                                                  ;; def=Pulse.Lib.PCM.Product.fst(94,11-98,60); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                  (and
                                                   ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                   (forall ((@x21 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x21
                                                        (FStar.Pervasives.Native.tuple2
                                                         uu___1020
                                                         uu___1021
                                                         @x0
                                                         @x1))
                                                       ;; def=FStar.PCM.fst(85,33-85,34); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                       (=
                                                        (FStar.Ghost.reveal
                                                         (U_max uu___1020 uu___1021)
                                                         (FStar.Pervasives.Native.tuple2
                                                          uu___1020
                                                          uu___1021
                                                          @x0
                                                          @x1)
                                                         @x4)
                                                        @x21))
                                                      ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(98,43-98,48)
                                                      (or
                                                       label_8
                                                       ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                       (Valid
                                                        ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                        (FStar.PCM.composable
                                                         (U_max uu___1020 uu___1021)
                                                         (FStar.Pervasives.Native.tuple2
                                                          uu___1020
                                                          uu___1021
                                                          @x0
                                                          @x1)
                                                         (Pulse.Lib.PCM.Product.pcm_prod
                                                          uu___1020
                                                          uu___1021
                                                          @x0
                                                          @x1
                                                          @x2
                                                          @x3)
                                                         (FStar.Ghost.reveal
                                                          (U_max uu___1020 uu___1021)
                                                          (FStar.Pervasives.Native.tuple2
                                                           uu___1020
                                                           uu___1021
                                                           @x0
                                                           @x1)
                                                          @x4)
                                                         @x19))))
                                                     :qid @query.18))
                                                   (implies
                                                    ;; def=Pulse.Lib.PCM.Product.fst(98,16-98,60); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                    (=
                                                     (FStar.PCM.op
                                                      (U_max uu___1020 uu___1021)
                                                      (FStar.Pervasives.Native.tuple2
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1)
                                                      (Pulse.Lib.PCM.Product.pcm_prod
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1
                                                       @x2
                                                       @x3)
                                                      (FStar.Ghost.reveal
                                                       (U_max uu___1020 uu___1021)
                                                       (FStar.Pervasives.Native.tuple2
                                                        uu___1020
                                                        uu___1021
                                                        @x0
                                                        @x1)
                                                       @x4)
                                                      @x19)
                                                     (FStar.Pervasives.Native.Mktuple2
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1
                                                      @x9
                                                      @x10))
                                                    ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(98,92-98,97)
                                                    (or
                                                     label_9
                                                     ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                     (Valid
                                                      ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                      (FStar.PCM.composable
                                                       (U_max uu___1020 uu___1021)
                                                       (FStar.Pervasives.Native.tuple2
                                                        uu___1020
                                                        uu___1021
                                                        @x0
                                                        @x1)
                                                       (Pulse.Lib.PCM.Product.pcm_prod
                                                        uu___1020
                                                        uu___1021
                                                        @x0
                                                        @x1
                                                        @x2
                                                        @x3)
                                                       @x5
                                                       @x19))))))
                                                 :qid @query.17))
                                               ;; def=Prims.fst(373,4-373,44); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                                               (forall ((@x20 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x20 (Prims.pure_post U_zero Prims.unit))
                                                   ;; def=Pulse.Lib.PCM.Product.fst(95,22-95,62); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                   (Valid
                                                    ;; def=Pulse.Lib.PCM.Product.fst(95,22-95,62); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                    (FStar.PCM.composable
                                                     (U_max uu___1020 uu___1021)
                                                     (FStar.Pervasives.Native.tuple2
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1)
                                                     (Pulse.Lib.PCM.Product.pcm_prod
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1
                                                      @x2
                                                      @x3)
                                                     (FStar.Ghost.reveal
                                                      (U_max uu___1020 uu___1021)
                                                      (FStar.Pervasives.Native.tuple2
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1)
                                                      @x4)
                                                     @x19))
                                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                   (forall ((@x21 Term))
                                                    (! (implies
                                                      (and
                                                       (or label_10 (HasType @x21 Prims.unit))
                                                       ;; def=Pulse.Lib.PCM.Product.fst(97,15-97,55); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                       (or
                                                        label_11
                                                        ;; def=Pulse.Lib.PCM.Product.fst(97,15-97,55); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                        (Valid
                                                         ;; def=Pulse.Lib.PCM.Product.fst(97,15-97,55); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                         (FStar.PCM.composable
                                                          (U_max uu___1020 uu___1021)
                                                          (FStar.Pervasives.Native.tuple2
                                                           uu___1020
                                                           uu___1021
                                                           @x0
                                                           @x1)
                                                          (Pulse.Lib.PCM.Product.pcm_prod
                                                           uu___1020
                                                           uu___1021
                                                           @x0
                                                           @x1
                                                           @x2
                                                           @x3)
                                                          @x5
                                                          @x19)))
                                                       (implies
                                                        ;; def=Pulse.Lib.PCM.Product.fst(98,16-98,60); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                        (=
                                                         (FStar.PCM.op
                                                          (U_max uu___1020 uu___1021)
                                                          (FStar.Pervasives.Native.tuple2
                                                           uu___1020
                                                           uu___1021
                                                           @x0
                                                           @x1)
                                                          (Pulse.Lib.PCM.Product.pcm_prod
                                                           uu___1020
                                                           uu___1021
                                                           @x0
                                                           @x1
                                                           @x2
                                                           @x3)
                                                          (FStar.Ghost.reveal
                                                           (U_max uu___1020 uu___1021)
                                                           (FStar.Pervasives.Native.tuple2
                                                            uu___1020
                                                            uu___1021
                                                            @x0
                                                            @x1)
                                                           @x4)
                                                          @x19)
                                                         (FStar.Pervasives.Native.Mktuple2
                                                          uu___1020
                                                          uu___1021
                                                          @x0
                                                          @x1
                                                          @x9
                                                          @x10))
                                                        ;; def=Pulse.Lib.PCM.Product.fst(98,65-98,102); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                        (or
                                                         label_12
                                                         ;; def=Pulse.Lib.PCM.Product.fst(98,65-98,102); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                         (=
                                                          (FStar.PCM.op
                                                           (U_max uu___1020 uu___1021)
                                                           (FStar.Pervasives.Native.tuple2
                                                            uu___1020
                                                            uu___1021
                                                            @x0
                                                            @x1)
                                                           (Pulse.Lib.PCM.Product.pcm_prod
                                                            uu___1020
                                                            uu___1021
                                                            @x0
                                                            @x1
                                                            @x2
                                                            @x3)
                                                           @x5
                                                           @x19)
                                                          @x18))))
                                                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                      (Valid
                                                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                       (ApplyTT @x20 @x21)))
                                                     :pattern
                                                      (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                       (Valid
                                                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                        (ApplyTT @x20 @x21)))
                                                     :qid @query.20)))
                                                  ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                  (forall ((@x21 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x21
                                                       (Tm_type (U_max uu___1020 uu___1021)))
                                                      ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                      (=
                                                       @x21
                                                       (FStar.Pervasives.Native.tuple2
                                                        uu___1020
                                                        uu___1021
                                                        @x0
                                                        @x1)))
                                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                     (forall ((@x22 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType
                                                          @x22
                                                          (FStar.Ghost.erased
                                                           (U_max uu___1020 uu___1021)
                                                           (FStar.Pervasives.Native.tuple2
                                                            uu___1020
                                                            uu___1021
                                                            @x0
                                                            @x1)))
                                                         ;; def=Pulse.Lib.PCM.Product.fst(100,4-101,62); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                         (= @x4 @x22))
                                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                        (forall ((@x23 Term))
                                                         (! (implies
                                                           (and
                                                            (HasType
                                                             @x23
                                                             (FStar.Pervasives.Native.tuple2
                                                              uu___1020
                                                              uu___1021
                                                              @x0
                                                              @x1))
                                                            ;; def=FStar.Pervasives.Native.fst(57,9-57,10); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                            (=
                                                             (FStar.Ghost.reveal
                                                              (U_max uu___1020 uu___1021)
                                                              (FStar.Pervasives.Native.tuple2
                                                               uu___1020
                                                               uu___1021
                                                               @x0
                                                               @x1)
                                                              @x4)
                                                             @x23))
                                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                           (forall ((@x24 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x24 @x0)
                                                               ;; def=FStar.PCM.fst(82,41-82,42); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                               (=
                                                                (FStar.Pervasives.Native.fst
                                                                 uu___1020
                                                                 uu___1021
                                                                 @x0
                                                                 @x1
                                                                 (FStar.Ghost.reveal
                                                                  (U_max uu___1020 uu___1021)
                                                                  (FStar.Pervasives.Native.tuple2
                                                                   uu___1020
                                                                   uu___1021
                                                                   @x0
                                                                   @x1)
                                                                  @x4))
                                                                @x24))
                                                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                              (forall ((@x25 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType @x25 Prims.prop)
                                                                  ;; def=Prims.fst(620,13-620,14); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                                  (=
                                                                   (FStar.PCM.composable
                                                                    uu___1020
                                                                    @x0
                                                                    @x2
                                                                    (FStar.Pervasives.Native.fst
                                                                     uu___1020
                                                                     uu___1021
                                                                     @x0
                                                                     @x1
                                                                     (FStar.Ghost.reveal
                                                                      (U_max uu___1020 uu___1021)
                                                                      (FStar.Pervasives.Native.tuple2
                                                                       uu___1020
                                                                       uu___1021
                                                                       @x0
                                                                       @x1)
                                                                      @x4))
                                                                    (FStar.Pervasives.Native.fst
                                                                     uu___1020
                                                                     uu___1021
                                                                     @x0
                                                                     @x1
                                                                     @x19))
                                                                   @x25))
                                                                 ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.PCM.Product.fst(100,4-100,10)
                                                                 (and
                                                                  ;; def=Pulse.Lib.PCM.Product.fst(100,11-100,62); use=Pulse.Lib.PCM.Product.fst(100,4-100,10)
                                                                  (or
                                                                   label_13
                                                                   ;; def=Pulse.Lib.PCM.Product.fst(100,11-100,62); use=Pulse.Lib.PCM.Product.fst(100,4-100,10)
                                                                   (Valid
                                                                    ;; def=Pulse.Lib.PCM.Product.fst(100,11-100,62); use=Pulse.Lib.PCM.Product.fst(100,4-100,10)
                                                                    (FStar.PCM.composable
                                                                     uu___1020
                                                                     @x0
                                                                     @x2
                                                                     (FStar.Pervasives.Native.fst
                                                                      uu___1020
                                                                      uu___1021
                                                                      @x0
                                                                      @x1
                                                                      (FStar.Ghost.reveal
                                                                       (U_max uu___1020 uu___1021)
                                                                       (FStar.Pervasives.Native.tuple2
                                                                        uu___1020
                                                                        uu___1021
                                                                        @x0
                                                                        @x1)
                                                                       @x4))
                                                                     (FStar.Pervasives.Native.fst
                                                                      uu___1020
                                                                      uu___1021
                                                                      @x0
                                                                      @x1
                                                                      @x19))))
                                                                  ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(100,4-100,10)
                                                                  (forall ((@x26 Term))
                                                                   (! (implies
                                                                     (and
                                                                      (HasType @x26 Prims.unit)
                                                                      ;; def=Pulse.Lib.PCM.Product.fst(100,11-100,62); use=Pulse.Lib.PCM.Product.fst(100,4-100,10)
                                                                      (Valid
                                                                       ;; def=Pulse.Lib.PCM.Product.fst(100,11-100,62); use=Pulse.Lib.PCM.Product.fst(100,4-100,10)
                                                                       (FStar.PCM.composable
                                                                        uu___1020
                                                                        @x0
                                                                        @x2
                                                                        (FStar.Pervasives.Native.fst
                                                                         uu___1020
                                                                         uu___1021
                                                                         @x0
                                                                         @x1
                                                                         (FStar.Ghost.reveal
                                                                          (U_max uu___1020 uu___1021)
                                                                          (FStar.Pervasives.Native.tuple2
                                                                           uu___1020
                                                                           uu___1021
                                                                           @x0
                                                                           @x1)
                                                                          @x4))
                                                                        (FStar.Pervasives.Native.fst
                                                                         uu___1020
                                                                         uu___1021
                                                                         @x0
                                                                         @x1
                                                                         @x19))))
                                                                     ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                                     (forall ((@x27 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType
                                                                          @x27
                                                                          (Tm_type
                                                                           (U_max
                                                                            uu___1020
                                                                            uu___1021)))
                                                                         ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                                         (=
                                                                          @x27
                                                                          (FStar.Pervasives.Native.tuple2
                                                                           uu___1020
                                                                           uu___1021
                                                                           @x0
                                                                           @x1)))
                                                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                                        (forall ((@x28 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType
                                                                             @x28
                                                                             (FStar.Ghost.erased
                                                                              (U_max
                                                                               uu___1020
                                                                               uu___1021)
                                                                              (FStar.Pervasives.Native.tuple2
                                                                               uu___1020
                                                                               uu___1021
                                                                               @x0
                                                                               @x1)))
                                                                            ;; def=Pulse.Lib.PCM.Product.fst(100,4-101,62); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                                            (= @x4 @x28))
                                                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                                           (forall ((@x29 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x29
                                                                                (FStar.Pervasives.Native.tuple2
                                                                                 uu___1020
                                                                                 uu___1021
                                                                                 @x0
                                                                                 @x1))
                                                                               ;; def=FStar.Pervasives.Native.fst(58,9-58,10); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                                               (=
                                                                                (FStar.Ghost.reveal
                                                                                 (U_max
                                                                                  uu___1020
                                                                                  uu___1021)
                                                                                 (FStar.Pervasives.Native.tuple2
                                                                                  uu___1020
                                                                                  uu___1021
                                                                                  @x0
                                                                                  @x1)
                                                                                 @x4)
                                                                                @x29))
                                                                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                                              (forall ((@x30 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType @x30 @x1)
                                                                                  ;; def=FStar.PCM.fst(82,41-82,42); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                                                  (=
                                                                                   (FStar.Pervasives.Native.snd
                                                                                    uu___1020
                                                                                    uu___1021
                                                                                    @x0
                                                                                    @x1
                                                                                    (FStar.Ghost.reveal
                                                                                     (U_max
                                                                                      uu___1020
                                                                                      uu___1021)
                                                                                     (FStar.Pervasives.Native.tuple2
                                                                                      uu___1020
                                                                                      uu___1021
                                                                                      @x0
                                                                                      @x1)
                                                                                     @x4))
                                                                                   @x30))
                                                                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                                                 (forall
                                                                                   ((@x31 Term))
                                                                                  (! (implies
                                                                                    (and
                                                                                     (HasType
                                                                                      @x31
                                                                                      Prims.prop)
                                                                                     ;; def=Prims.fst(620,13-620,14); use=Pulse.Lib.PCM.Product.fst(100,4-101,62)
                                                                                     (=
                                                                                      (FStar.PCM.composable
                                                                                       uu___1021
                                                                                       @x1
                                                                                       @x3
                                                                                       (FStar.Pervasives.Native.snd
                                                                                        uu___1020
                                                                                        uu___1021
                                                                                        @x0
                                                                                        @x1
                                                                                        (FStar.Ghost.reveal
                                                                                         (U_max
                                                                                          uu___1020
                                                                                          uu___1021)
                                                                                         (FStar.Pervasives.Native.tuple2
                                                                                          uu___1020
                                                                                          uu___1021
                                                                                          @x0
                                                                                          @x1)
                                                                                         @x4))
                                                                                       (FStar.Pervasives.Native.snd
                                                                                        uu___1020
                                                                                        uu___1021
                                                                                        @x0
                                                                                        @x1
                                                                                        @x19))
                                                                                      @x31))
                                                                                    ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.PCM.Product.fst(101,4-101,10)
                                                                                    (and
                                                                                     ;; def=Pulse.Lib.PCM.Product.fst(101,11-101,62); use=Pulse.Lib.PCM.Product.fst(101,4-101,10)
                                                                                     (or
                                                                                      label_14
                                                                                      ;; def=Pulse.Lib.PCM.Product.fst(101,11-101,62); use=Pulse.Lib.PCM.Product.fst(101,4-101,10)
                                                                                      (Valid
                                                                                       ;; def=Pulse.Lib.PCM.Product.fst(101,11-101,62); use=Pulse.Lib.PCM.Product.fst(101,4-101,10)
                                                                                       (FStar.PCM.composable
                                                                                        uu___1021
                                                                                        @x1
                                                                                        @x3
                                                                                        (FStar.Pervasives.Native.snd
                                                                                         uu___1020
                                                                                         uu___1021
                                                                                         @x0
                                                                                         @x1
                                                                                         (FStar.Ghost.reveal
                                                                                          (U_max
                                                                                           uu___1020
                                                                                           uu___1021)
                                                                                          (FStar.Pervasives.Native.tuple2
                                                                                           uu___1020
                                                                                           uu___1021
                                                                                           @x0
                                                                                           @x1)
                                                                                          @x4))
                                                                                        (FStar.Pervasives.Native.snd
                                                                                         uu___1020
                                                                                         uu___1021
                                                                                         @x0
                                                                                         @x1
                                                                                         @x19))))
                                                                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.PCM.Product.fst(101,4-101,10)
                                                                                     (forall
                                                                                       ((@x32 Term))
                                                                                      (! (implies
                                                                                        (and
                                                                                         (HasType
                                                                                          @x32
                                                                                          Prims.unit)
                                                                                         ;; def=Pulse.Lib.PCM.Product.fst(101,11-101,62); use=Pulse.Lib.PCM.Product.fst(101,4-101,10)
                                                                                         (Valid
                                                                                          ;; def=Pulse.Lib.PCM.Product.fst(101,11-101,62); use=Pulse.Lib.PCM.Product.fst(101,4-101,10)
                                                                                          (FStar.PCM.composable
                                                                                           uu___1021
                                                                                           @x1
                                                                                           @x3
                                                                                           (FStar.Pervasives.Native.snd
                                                                                            uu___1020
                                                                                            uu___1021
                                                                                            @x0
                                                                                            @x1
                                                                                            (FStar.Ghost.reveal
                                                                                             (U_max
                                                                                              uu___1020
                                                                                              uu___1021)
                                                                                             (FStar.Pervasives.Native.tuple2
                                                                                              uu___1020
                                                                                              uu___1021
                                                                                              @x0
                                                                                              @x1)
                                                                                             @x4))
                                                                                           (FStar.Pervasives.Native.snd
                                                                                            uu___1020
                                                                                            uu___1021
                                                                                            @x0
                                                                                            @x1
                                                                                            @x19))))
                                                                                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(101,4-101,10)
                                                                                        (Valid
                                                                                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.PCM.Product.fst(101,4-101,10)
                                                                                         (ApplyTT
                                                                                          @x20
                                                                                          @x32)))
                                                                                       :qid
                                                                                        @query.32))))
                                                                                   :qid @query.31)))
                                                                                :qid @query.30)))
                                                                             :qid @query.29)))
                                                                          :qid @query.28)))
                                                                       :qid @query.27)))
                                                                    :qid @query.26))))
                                                                :qid @query.25)))
                                                             :qid @query.24)))
                                                          :qid @query.23)))
                                                       :qid @query.22)))
                                                    :qid @query.21)))
                                                 :qid @query.19))))
                                             :qid @query.16))
                                           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                                           (forall ((@x19 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x19
                                                (Tm_arrow_b6f2b7ad68749c77dc8cd3001036da00
                                                 uu___1020
                                                 uu___1021
                                                 @x0
                                                 @x1
                                                 @x2
                                                 @x3
                                                 @x4
                                                 @x5
                                                 @x9
                                                 @x10
                                                 @x18))
                                               ;; def=Pulse.Lib.PCM.Product.fst(91,17-103,3); use=Pulse.Lib.PCM.Product.fst(91,17-103,3)
                                               (forall ((@x20 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x20
                                                    (FStar.Pervasives.Native.tuple2
                                                     uu___1020
                                                     uu___1021
                                                     @x0
                                                     @x1))
                                                   ;; def=Pulse.Lib.PCM.Product.fst(95,22-95,62); use=Pulse.Lib.PCM.Product.fst(95,22-95,62)
                                                   (Valid
                                                    ;; def=Pulse.Lib.PCM.Product.fst(95,22-95,62); use=Pulse.Lib.PCM.Product.fst(95,22-95,62)
                                                    (FStar.PCM.composable
                                                     (U_max uu___1020 uu___1021)
                                                     (FStar.Pervasives.Native.tuple2
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1)
                                                     (Pulse.Lib.PCM.Product.pcm_prod
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1
                                                      @x2
                                                      @x3)
                                                     (FStar.Ghost.reveal
                                                      (U_max uu___1020 uu___1021)
                                                      (FStar.Pervasives.Native.tuple2
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1)
                                                      @x4)
                                                     @x20)))
                                                  ;; def=Pulse.Lib.PCM.Product.fst(97,15-98,103); use=Pulse.Lib.PCM.Product.fst(97,15-98,103)
                                                  (and
                                                   ;; def=Pulse.Lib.PCM.Product.fst(97,15-97,55); use=Pulse.Lib.PCM.Product.fst(97,15-97,55)
                                                   (Valid
                                                    ;; def=Pulse.Lib.PCM.Product.fst(97,15-97,55); use=Pulse.Lib.PCM.Product.fst(97,15-97,55)
                                                    (FStar.PCM.composable
                                                     (U_max uu___1020 uu___1021)
                                                     (FStar.Pervasives.Native.tuple2
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1)
                                                     (Pulse.Lib.PCM.Product.pcm_prod
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1
                                                      @x2
                                                      @x3)
                                                     @x5
                                                     @x20))
                                                   ;; def=Pulse.Lib.PCM.Product.fst(98,15-98,103); use=Pulse.Lib.PCM.Product.fst(98,15-98,103)
                                                   (implies
                                                    ;; def=Pulse.Lib.PCM.Product.fst(98,16-98,60); use=Pulse.Lib.PCM.Product.fst(98,16-98,60)
                                                    (=
                                                     (FStar.PCM.op
                                                      (U_max uu___1020 uu___1021)
                                                      (FStar.Pervasives.Native.tuple2
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1)
                                                      (Pulse.Lib.PCM.Product.pcm_prod
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1
                                                       @x2
                                                       @x3)
                                                      (FStar.Ghost.reveal
                                                       (U_max uu___1020 uu___1021)
                                                       (FStar.Pervasives.Native.tuple2
                                                        uu___1020
                                                        uu___1021
                                                        @x0
                                                        @x1)
                                                       @x4)
                                                      @x20)
                                                     (FStar.Pervasives.Native.Mktuple2
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1
                                                      @x9
                                                      @x10))
                                                    ;; def=Pulse.Lib.PCM.Product.fst(98,65-98,102); use=Pulse.Lib.PCM.Product.fst(98,65-98,102)
                                                    (=
                                                     (FStar.PCM.op
                                                      (U_max uu___1020 uu___1021)
                                                      (FStar.Pervasives.Native.tuple2
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1)
                                                      (Pulse.Lib.PCM.Product.pcm_prod
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1
                                                       @x2
                                                       @x3)
                                                      @x5
                                                      @x20)
                                                     @x18))))
                                                 :pattern (Tm_unit)
                                                 :qid @query.34)))
                                              ;; def=FStar.PCM.fst(159,4-163,53); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                              (and
                                               ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                               (or
                                                label_15
                                                ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                                (Valid
                                                 ;; def=FStar.PCM.fst(159,4-159,18); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (FStar.PCM.__proj__Mkpcm__item__refine@tok
                                                     (U_max uu___1020 uu___1021))
                                                    (FStar.Pervasives.Native.tuple2
                                                     uu___1020
                                                     uu___1021
                                                     @x0
                                                     @x1))
                                                   (Pulse.Lib.PCM.Product.pcm_prod
                                                    uu___1020
                                                    uu___1021
                                                    @x0
                                                    @x1
                                                    @x2
                                                    @x3))
                                                  @x18)))
                                               ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                               (or
                                                label_16
                                                ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                                (Valid
                                                 ;; def=FStar.PCM.fst(160,4-160,24); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                                 (FStar.PCM.compatible
                                                  (U_max uu___1020 uu___1021)
                                                  (FStar.Pervasives.Native.tuple2
                                                   uu___1020
                                                   uu___1021
                                                   @x0
                                                   @x1)
                                                  (Pulse.Lib.PCM.Product.pcm_prod
                                                   uu___1020
                                                   uu___1021
                                                   @x0
                                                   @x1
                                                   @x2
                                                   @x3)
                                                  @x5
                                                  @x18)))
                                               ;; def=FStar.PCM.fst(161,4-163,53); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                               (forall ((@x20 Term))
                                                (! (implies
                                                  (HasType
                                                   @x20
                                                   (Tm_refine_b9c2f2bc0f1aeac18ae2754cfd9a37ce
                                                    uu___1020
                                                    uu___1021
                                                    @x0
                                                    @x1
                                                    @x2
                                                    @x3
                                                    @x4))
                                                  ;; def=FStar.PCM.fst(162,7-163,52); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                                  (and
                                                   ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                                   (or
                                                    label_17
                                                    ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                                    (Valid
                                                     ;; def=FStar.PCM.fst(162,7-162,27); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                                     (FStar.PCM.composable
                                                      (U_max uu___1020 uu___1021)
                                                      (FStar.Pervasives.Native.tuple2
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1)
                                                      (Pulse.Lib.PCM.Product.pcm_prod
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1
                                                       @x2
                                                       @x3)
                                                      @x5
                                                      @x20)))
                                                   (implies
                                                    ;; def=FStar.PCM.fst(163,8-163,25); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                                    (=
                                                     (FStar.PCM.op
                                                      (U_max uu___1020 uu___1021)
                                                      (FStar.Pervasives.Native.tuple2
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1)
                                                      (Pulse.Lib.PCM.Product.pcm_prod
                                                       uu___1020
                                                       uu___1021
                                                       @x0
                                                       @x1
                                                       @x2
                                                       @x3)
                                                      (FStar.Ghost.reveal
                                                       (U_max uu___1020 uu___1021)
                                                       (FStar.Pervasives.Native.tuple2
                                                        uu___1020
                                                        uu___1021
                                                        @x0
                                                        @x1)
                                                       @x4)
                                                      @x20)
                                                     @x8)
                                                    ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                                    (or
                                                     label_18
                                                     ;; def=FStar.PCM.fst(163,30-163,51); use=Pulse.Lib.PCM.Product.fst(103,2-103,3)
                                                     (=
                                                      (FStar.PCM.op
                                                       (U_max uu___1020 uu___1021)
                                                       (FStar.Pervasives.Native.tuple2
                                                        uu___1020
                                                        uu___1021
                                                        @x0
                                                        @x1)
                                                       (Pulse.Lib.PCM.Product.pcm_prod
                                                        uu___1020
                                                        uu___1021
                                                        @x0
                                                        @x1
                                                        @x2
                                                        @x3)
                                                       @x5
                                                       @x20)
                                                      @x18)))))
                                                 :pattern
                                                  ((FStar.PCM.composable
                                                    (U_max uu___1020 uu___1021)
                                                    (FStar.Pervasives.Native.tuple2
                                                     uu___1020
                                                     uu___1021
                                                     @x0
                                                     @x1)
                                                    (Pulse.Lib.PCM.Product.pcm_prod
                                                     uu___1020
                                                     uu___1021
                                                     @x0
                                                     @x1
                                                     @x2
                                                     @x3)
                                                    (FStar.Ghost.reveal
                                                     (U_max uu___1020 uu___1021)
                                                     (FStar.Pervasives.Native.tuple2
                                                      uu___1020
                                                      uu___1021
                                                      @x0
                                                      @x1)
                                                     @x4)
                                                    @x20))
                                                 :qid @query.35))))
                                             :qid @query.33))))
                                         :qid @query.13)))
                                      :qid @query.12)))
                                   :qid @query.11)))
                                :qid @query.10))))
                            :qid @query.9)))
                         :qid @query.8)))
                      :qid @query.7))))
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

; QUERY ID: (Pulse.Lib.PCM.Product.mk_frame_preserving_upd, 1)
; STATUS: unsat
