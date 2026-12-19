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

(declare-fun FStar.Calc.calc_pack (Universe Term Term Term Term) Term)
(declare-fun FStar.FunctionalQueue.empty (Universe Term) Term)
(declare-fun FStar.FunctionalQueue.equal (Universe Term Term Term) Term)
(declare-fun FStar.FunctionalQueue.queue (Universe Term) Term)
(declare-fun FStar.FunctionalQueue.queue_of_list (Universe Term Term) Term)
(declare-fun FStar.FunctionalQueue.queue_of_seq (Universe Term Term) Term)
(declare-fun FStar.FunctionalQueue.queue_to_list (Universe Term Term) Term)
(declare-fun FStar.FunctionalQueue.queue_to_seq (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.append (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.append.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.hd (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.index.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.isEmpty (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.length (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.length.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.op_At (Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.rev (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.rev_acc (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.rev_acc.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.snoc (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.tail (Universe Term Term) Term)
(declare-fun FStar.List.Tot.Base.tl (Universe Term Term) Term)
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
 FStar.Pervasives.Native.__proj__Mktuple2__item___1
 (Universe Universe Term Term Term)
 Term)
(declare-fun
 FStar.Pervasives.Native.__proj__Mktuple2__item___2
 (Universe Universe Term Term Term)
 Term)
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.snd (Universe Universe Term Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
(declare-fun FStar.Preorder.relation (Universe Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Seq.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.create (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.empty (Universe Term) Term)
(declare-fun FStar.Seq.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.length (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.op_At_Bar (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.seq (Universe Term) Term)
(declare-fun FStar.Seq.Base.seq_of_list (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.seq_to_list (Universe Term Term) Term)
(declare-fun FStar.Seq.Properties.snoc (Universe Term Term Term) Term)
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
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
; _: a -> _: a -> Prims.prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_0ce91af3d6762ea7d913b870f9e33a01 (Universe Term) Term)
(declare-fun Tm_refine_160fe7faad9a466b3cae8455bac5be60 (Universe Term Term) Term)
(declare-fun Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 (Universe Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_444061fd0bd0053c4f27fa233082c9ca (Universe Term Term Term) Term)
(declare-fun Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 (Universe Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_97286b406018c8659cdb053df840f284 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b21f98b6ca50013c6e539e770c013c08 (Universe Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
(declare-fun Tm_refine_f3a1334d3b10190c1395939660b6a4d8 (Universe Term Term) Term)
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
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.append.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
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
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.rev_acc.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.append.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.append.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,8-90,13); use=FStar.List.Tot.Base.fst(90,8-90,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.index.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.index.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.index.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.index.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.index.fuel_instrumented))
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
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.rev_acc.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.rev_acc.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.rev_acc.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
; interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2))
     (and
      ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.1))
      (IsTotFun @x0)
      ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u2)))
    :qid FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
  :named FStar.Preorder_interpretation_Tm_arrow_e45db00acd4175c5113071bde065fbe3))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple2; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple2; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,5-54,11); use=FStar.Pervasives.Native.fst(54,5-54,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 125 (Term_constr_id (FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.Native.tuple2 @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple2))
  :named constructor_distinct_FStar.Pervasives.Native.tuple2))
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
; Equation for FStar.FunctionalQueue.empty
;;; Fact-ids: Name FStar.FunctionalQueue.empty; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(39,4-39,9); use=FStar.FunctionalQueue.fst(39,4-39,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.FunctionalQueue.empty @u0 @x1)
     (FStar.Pervasives.Native.Mktuple2
      @u0
      @u0
      (Prims.list @u0 @x1)
      (Prims.list @u0 @x1)
      (Prims.Nil @u0 @x1)
      (Prims.Nil @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.empty @u0 @x1))
    :qid equation_FStar.FunctionalQueue.empty))
  :named equation_FStar.FunctionalQueue.empty))
; Equation for FStar.FunctionalQueue.equal
;;; Fact-ids: Name FStar.FunctionalQueue.equal; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(59,4-59,9); use=FStar.FunctionalQueue.fst(59,4-59,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3)
     (Prims.eq2
      @u0
      (FStar.Seq.Base.seq @u0 @x1)
      (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2)
      (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x3)))
    :pattern ((FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3))
    :qid equation_FStar.FunctionalQueue.equal))
  :named equation_FStar.FunctionalQueue.equal))
; Equation for FStar.FunctionalQueue.queue
;;; Fact-ids: Name FStar.FunctionalQueue.queue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(37,5-37,10); use=FStar.FunctionalQueue.fst(37,5-37,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.FunctionalQueue.queue @u0 @x1) (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u0 @x1))
    :pattern ((FStar.FunctionalQueue.queue @u0 @x1))
    :qid equation_FStar.FunctionalQueue.queue))
  :named equation_FStar.FunctionalQueue.queue))
; Equation for FStar.FunctionalQueue.queue_of_list
;;; Fact-ids: Name FStar.FunctionalQueue.queue_of_list; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(48,4-48,17); use=FStar.FunctionalQueue.fst(48,4-48,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FunctionalQueue.queue_of_list @u0 @x1 @x2)
     (let ((@lb3 @x2))
      (ite
       (is-Prims.Nil @lb3)
       (FStar.FunctionalQueue.empty @u0 @x1)
       (FStar.Pervasives.Native.Mktuple2
        @u0
        @u0
        (Prims.list @u0 @x1)
        (Prims.list @u0 @x1)
        @x2
        (Prims.Nil @u0 @x1)))))
    :pattern ((FStar.FunctionalQueue.queue_of_list @u0 @x1 @x2))
    :qid equation_FStar.FunctionalQueue.queue_of_list))
  :named equation_FStar.FunctionalQueue.queue_of_list))
; Equation for FStar.FunctionalQueue.queue_of_seq
;;; Fact-ids: Name FStar.FunctionalQueue.queue_of_seq; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(56,4-56,16); use=FStar.FunctionalQueue.fst(56,4-56,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FunctionalQueue.queue_of_seq @u0 @x1 @x2)
     (FStar.FunctionalQueue.queue_of_list @u0 @x1 (FStar.Seq.Base.seq_to_list @u0 @x1 @x2)))
    :pattern ((FStar.FunctionalQueue.queue_of_seq @u0 @x1 @x2))
    :qid equation_FStar.FunctionalQueue.queue_of_seq))
  :named equation_FStar.FunctionalQueue.queue_of_seq))
; Equation for FStar.FunctionalQueue.queue_to_list
;;; Fact-ids: Name FStar.FunctionalQueue.queue_to_list; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(42,4-42,17); use=FStar.FunctionalQueue.fst(42,4-42,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FunctionalQueue.queue_to_list @u0 @x1 @x2)
     (let
       ((@lb3 (FStar.Pervasives.Native.fst @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x2)))
      (ite
       (is-Prims.Nil @lb3)
       (Prims.Nil @u0 @x1)
       (FStar.List.Tot.Base.op_At
        @u0
        @x1
        (FStar.Pervasives.Native.fst @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x2)
        (FStar.List.Tot.Base.rev
         @u0
         @x1
         (FStar.Pervasives.Native.snd @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x2))))))
    :pattern ((FStar.FunctionalQueue.queue_to_list @u0 @x1 @x2))
    :qid equation_FStar.FunctionalQueue.queue_to_list))
  :named equation_FStar.FunctionalQueue.queue_to_list))
; Equation for FStar.FunctionalQueue.queue_to_seq
;;; Fact-ids: Name FStar.FunctionalQueue.queue_to_seq; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(53,4-53,16); use=FStar.FunctionalQueue.fst(53,4-53,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2)
     (FStar.Seq.Base.seq_of_list @u0 @x1 (FStar.FunctionalQueue.queue_to_list @u0 @x1 @x2)))
    :pattern ((FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2))
    :qid equation_FStar.FunctionalQueue.queue_to_seq))
  :named equation_FStar.FunctionalQueue.queue_to_seq))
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
; Equation for FStar.List.Tot.Base.isEmpty
;;; Fact-ids: Name FStar.List.Tot.Base.isEmpty; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(32,4-32,11); use=FStar.List.Tot.Base.fst(32,4-32,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.isEmpty @u0 @x1 @x2)
     (let ((@lb3 @x2)) (ite (is-Prims.Nil @lb3) (BoxBool true) (BoxBool false))))
    :pattern ((FStar.List.Tot.Base.isEmpty @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.isEmpty))
  :named equation_FStar.List.Tot.Base.isEmpty))
; Equation for FStar.List.Tot.Base.op_At
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3) (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid equation_FStar.List.Tot.Base.op_At))
  :named equation_FStar.List.Tot.Base.op_At))
; Equation for FStar.List.Tot.Base.rev
;;; Fact-ids: Name FStar.List.Tot.Base.rev; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(115,4-115,7); use=FStar.List.Tot.Base.fst(115,4-115,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.rev @u0 @x1 @x2)
     (FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 (Prims.Nil @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.rev @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.rev))
  :named equation_FStar.List.Tot.Base.rev))
; Equation for FStar.List.Tot.Base.snoc
;;; Fact-ids: Name FStar.List.Tot.Base.snoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(137,4-137,8); use=FStar.List.Tot.Base.fst(137,4-137,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.snoc @u0 @x1 @x2)
     (let ((@lb3 @x2))
      (FStar.List.Tot.Base.append
       @u0
       @x1
       (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)
       (Prims.Cons @u0 @x1 (FStar.Pervasives.Native.Mktuple2_@_2 @lb3) (Prims.Nil @u0 @x1)))))
    :pattern ((FStar.List.Tot.Base.snoc @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.snoc))
  :named equation_FStar.List.Tot.Base.snoc))
; Equation for FStar.List.Tot.Base.tail
;;; Fact-ids: Name FStar.List.Tot.Base.tail; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(46,4-46,8); use=FStar.List.Tot.Base.fst(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.List.Tot.Base.tail @u0 @x1 @x2)
     (let ((@lb3 @x2)) (ite (is-Prims.Cons @lb3) (Prims.Cons_@tl @lb3) Tm_unit)))
    :pattern ((FStar.List.Tot.Base.tail @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.tail))
  :named equation_FStar.List.Tot.Base.tail))
; Equation for FStar.List.Tot.Base.tl
;;; Fact-ids: Name FStar.List.Tot.Base.tl; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(53,4-53,6); use=FStar.List.Tot.Base.fst(53,4-53,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.List.Tot.Base.tl @u0 @x1 @x2) (FStar.List.Tot.Base.tail @u0 @x1 @x2))
    :pattern ((FStar.List.Tot.Base.tl @u0 @x1 @x2))
    :qid equation_FStar.List.Tot.Base.tl))
  :named equation_FStar.List.Tot.Base.tl))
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
; Equation for FStar.Preorder.relation
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.Preorder.relation @u0 @x1) (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x1 @u0))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid equation_FStar.Preorder.relation))
  :named equation_FStar.Preorder.relation))
; Equation for FStar.Seq.Base.op_At_Bar
;;; Fact-ids: Name FStar.Seq.Base.op_At_Bar; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(62,4-62,13); use=FStar.Seq.Base.fsti(62,4-62,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Seq.Base.op_At_Bar @u0 @x1 @x2 @x3) (FStar.Seq.Base.append @u0 @x1 @x2 @x3))
    :pattern ((FStar.Seq.Base.op_At_Bar @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Base.op_At_Bar))
  :named equation_FStar.Seq.Base.op_At_Bar))
; Equation for FStar.Seq.Properties.snoc
;;; Fact-ids: Name FStar.Seq.Properties.snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(316,4-316,8); use=FStar.Seq.Properties.fsti(316,4-316,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3)
     (FStar.Seq.Base.append @u0 @x1 @x2 (FStar.Seq.Base.create @u0 @x1 (BoxInt 1) @x3)))
    :pattern ((FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Properties.snoc))
  :named equation_FStar.Seq.Properties.snoc))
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
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.append
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x3))
       (ite
        (is-Prims.Nil @lb5)
        @x4
        (ite
         (is-Prims.Cons @lb5)
         (Prims.Cons
          @u1
          @x2
          (Prims.Cons_@hd @lb5)
          (FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb5) @x4))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.append.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.append.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.index
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,8-90,13); use=FStar.List.Tot.Base.fst(90,8-90,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u1 @x2 @x3)))
     (=
      (FStar.List.Tot.Base.index.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 (Prims.op_Equality Prims.int @x4 (BoxInt 0))))
       (ite
        (= @lb5 (BoxBool true))
        (FStar.List.Tot.Base.hd @u1 @x2 @x3)
        (FStar.List.Tot.Base.index.fuel_instrumented
         @u0
         @u1
         @x2
         (FStar.List.Tot.Base.tl @u1 @x2 @x3)
         (Prims.op_Subtraction @x4 (BoxInt 1)))))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.index.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.index.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.index.fuel_instrumented))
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
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.rev_acc
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.rev_acc.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x3))
       (ite
        (is-Prims.Nil @lb5)
        @x4
        (ite
         (is-Prims.Cons @lb5)
         (FStar.List.Tot.Base.rev_acc.fuel_instrumented
          @u0
          @u1
          @x2
          (Prims.Cons_@tl @lb5)
          (Prims.Cons @u1 @x2 (Prims.Cons_@hd @lb5) @x4))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.rev_acc.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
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
; haseq for Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2
;;; Fact-ids: Name FStar.FunctionalQueue.queue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(37,15-37,75); use=FStar.FunctionalQueue.fst(37,15-37,75)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u0 @x1)))
     (Valid
      (Prims.hasEq
       (U_max @u0 @u0)
       (FStar.Pervasives.Native.tuple2 @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1)))))
    :pattern
     ((Valid (Prims.hasEq (U_max @u0 @u0) (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u0 @x1))))
    :qid haseqTm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2))
  :named haseqTm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2))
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
; haseq for Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3
;;; Fact-ids: Name FStar.List.Tot.Properties.lemma_index_memP; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(42,42-42,63); use=FStar.List.Tot.Properties.fsti(42,42-42,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2))))
    :qid haseqTm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
  :named haseqTm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_97286b406018c8659cdb053df840f284
;;; Fact-ids: Name FStar.Seq.Base.seq_to_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(28,42-28,79); use=FStar.Seq.Base.fsti(28,42-28,79)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_97286b406018c8659cdb053df840f284 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_97286b406018c8659cdb053df840f284 @u0 @x1 @x2))))
    :qid haseqTm_refine_97286b406018c8659cdb053df840f284))
  :named haseqTm_refine_97286b406018c8659cdb053df840f284))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_b21f98b6ca50013c6e539e770c013c08
;;; Fact-ids: Name FStar.Seq.Base.seq_of_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(30,43-30,79); use=FStar.Seq.Base.fsti(30,43-30,79)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u0 @x1 @x2))))
    :qid haseqTm_refine_b21f98b6ca50013c6e539e770c013c08))
  :named haseqTm_refine_b21f98b6ca50013c6e539e770c013c08))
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
; haseq for Tm_refine_f3a1334d3b10190c1395939660b6a4d8
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,29-90,50); use=FStar.List.Tot.Base.fst(90,29-90,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u0 @x1 @x2))))
    :qid haseqTm_refine_f3a1334d3b10190c1395939660b6a4d8))
  :named haseqTm_refine_f3a1334d3b10190c1395939660b6a4d8))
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
; kinding_Tm_arrow_e45db00acd4175c5113071bde065fbe3
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,15-20,39); use=FStar.Preorder.fst(20,25-20,39)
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
; Lemma: FStar.FunctionalQueue.lemma_empty_ok
;;; Fact-ids: Name FStar.FunctionalQueue.lemma_empty_ok; Namespace FStar.FunctionalQueue
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     ;; def=FStar.FunctionalQueue.fsti(61,2-61,38); use=FStar.FunctionalQueue.fst(110,4-110,18)
     (=
      (FStar.FunctionalQueue.queue_to_seq @u0 @x1 (FStar.FunctionalQueue.empty @u0 @x1))
      (FStar.Seq.Base.empty @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.empty @u0 @x1))
    :qid lemma_FStar.FunctionalQueue.lemma_empty_ok))
  :named lemma_FStar.FunctionalQueue.lemma_empty_ok))
; Lemma: FStar.FunctionalQueue.lemma_eq_elim
;;; Fact-ids: Name FStar.FunctionalQueue.lemma_eq_elim; Namespace FStar.FunctionalQueue
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1))
      (HasType @x3 (FStar.FunctionalQueue.queue @u0 @x1))
      ;; def=FStar.FunctionalQueue.fsti(42,12-42,25); use=FStar.FunctionalQueue.fst(63,4-63,17)
      (Valid
       ;; def=FStar.FunctionalQueue.fsti(42,12-42,25); use=FStar.FunctionalQueue.fst(63,4-63,17)
       (FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3)))
     ;; def=FStar.FunctionalQueue.fsti(43,11-43,45); use=FStar.FunctionalQueue.fst(63,4-63,17)
     (=
      (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2)
      (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x3)))
    :pattern ((FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.FunctionalQueue.lemma_eq_elim))
  :named lemma_FStar.FunctionalQueue.lemma_eq_elim))
; Lemma: FStar.FunctionalQueue.lemma_eq_intro
;;; Fact-ids: Name FStar.FunctionalQueue.lemma_eq_intro; Namespace FStar.FunctionalQueue
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1))
      (HasType @x3 (FStar.FunctionalQueue.queue @u0 @x1))
      ;; def=FStar.FunctionalQueue.fsti(37,12-37,57); use=FStar.FunctionalQueue.fst(61,4-61,18)
      (Valid
       ;; def=FStar.FunctionalQueue.fsti(37,12-37,57); use=FStar.FunctionalQueue.fst(61,4-61,18)
       (FStar.Seq.Base.equal
        @u0
        @x1
        (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2)
        (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x3))))
     ;; def=FStar.FunctionalQueue.fsti(38,11-38,24); use=FStar.FunctionalQueue.fst(61,4-61,18)
     (Valid
      ;; def=FStar.FunctionalQueue.fsti(38,11-38,24); use=FStar.FunctionalQueue.fst(61,4-61,18)
      (FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3)))
    :pattern ((FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3))
    :qid lemma_FStar.FunctionalQueue.lemma_eq_intro))
  :named lemma_FStar.FunctionalQueue.lemma_eq_intro))
; Lemma: FStar.FunctionalQueue.lemma_queue_seq_bij
;;; Fact-ids: Name FStar.FunctionalQueue.lemma_queue_seq_bij; Namespace FStar.FunctionalQueue
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1)))
     ;; def=FStar.FunctionalQueue.fsti(51,2-51,43); use=FStar.FunctionalQueue.fst(85,4-85,23)
     (Valid
      ;; def=FStar.FunctionalQueue.fsti(51,2-51,43); use=FStar.FunctionalQueue.fst(85,4-85,23)
      (FStar.FunctionalQueue.equal
       @u0
       @x1
       (FStar.FunctionalQueue.queue_of_seq @u0 @x1 (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2))
       @x2)))
    :pattern ((FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2))
    :qid lemma_FStar.FunctionalQueue.lemma_queue_seq_bij))
  :named lemma_FStar.FunctionalQueue.lemma_queue_seq_bij))
; Lemma: FStar.FunctionalQueue.lemma_seq_queue_bij
;;; Fact-ids: Name FStar.FunctionalQueue.lemma_seq_queue_bij; Namespace FStar.FunctionalQueue
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.FunctionalQueue.fsti(47,2-47,38); use=FStar.FunctionalQueue.fst(79,4-79,23)
     (=
      (FStar.FunctionalQueue.queue_to_seq @u0 @x1 (FStar.FunctionalQueue.queue_of_seq @u0 @x1 @x2))
      @x2))
    :pattern ((FStar.FunctionalQueue.queue_of_seq @u0 @x1 @x2))
    :qid lemma_FStar.FunctionalQueue.lemma_seq_queue_bij))
  :named lemma_FStar.FunctionalQueue.lemma_seq_queue_bij))
; Lemma: FStar.List.Tot.Properties.append_l_nil
;;; Fact-ids: Name FStar.List.Tot.Properties.append_l_nil; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     ;; def=FStar.List.Tot.Properties.fsti(123,17-123,28); use=FStar.List.Tot.Properties.fsti(123,17-123,28)
     (= (FStar.List.Tot.Base.op_At @u0 @x1 @x2 (Prims.Nil @u0 @x1)) @x2))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 (Prims.Nil @u0 @x1)))
    :qid lemma_FStar.List.Tot.Properties.append_l_nil))
  :named lemma_FStar.List.Tot.Properties.append_l_nil))
; Lemma: FStar.List.Tot.Properties.append_length
;;; Fact-ids: Name FStar.List.Tot.Properties.append_length; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     ;; def=FStar.List.Tot.Properties.fsti(139,17-139,57); use=FStar.List.Tot.Properties.fsti(139,17-139,57)
     (=
      (FStar.List.Tot.Base.length.fuel_instrumented
       ZFuel
       @u0
       @x1
       (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
      (Prims.op_Addition
       (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x1 @x2)
       (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u0 @x1 @x3))))
    :pattern
     ((FStar.List.Tot.Base.length.fuel_instrumented
       ZFuel
       @u0
       @x1
       (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.List.Tot.Properties.append_length))
  :named lemma_FStar.List.Tot.Properties.append_length))
; Lemma: FStar.List.Tot.Properties.precedes_append_cons_r
;;; Fact-ids: Name FStar.List.Tot.Properties.precedes_append_cons_r; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Prims.list @u0 @x1)))
     ;; def=FStar.List.Tot.Properties.fsti(750,11-750,37); use=FStar.List.Tot.Properties.fsti(750,11-750,37)
     (Valid
      ;; def=FStar.List.Tot.Properties.fsti(750,11-750,37); use=FStar.List.Tot.Properties.fsti(750,11-750,37)
      (Prims.precedes
       @u0
       @u0
       @x1
       (Prims.list @u0 @x1)
       @x3
       (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u0 @x1 @x2 (Prims.Cons @u0 @x1 @x3 @x4)))))
    :pattern
     ((Prims.precedes
       @u0
       @u0
       @x1
       (Prims.list @u0 @x1)
       @x3
       (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u0 @x1 @x2 (Prims.Cons @u0 @x1 @x3 @x4))))
    :qid lemma_FStar.List.Tot.Properties.precedes_append_cons_r))
  :named lemma_FStar.List.Tot.Properties.precedes_append_cons_r))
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
; Lemma: FStar.Seq.Base.lemma_seq_of_list_cons
;;; Fact-ids: Name FStar.Seq.Base.lemma_seq_of_list_cons; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (Prims.list @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(82,11-82,60); use=FStar.Seq.Base.fsti(82,11-82,60)
     (=
      (FStar.Seq.Base.seq_of_list @u0 @x1 (Prims.Cons @u0 @x1 @x2 @x3))
      (FStar.Seq.Base.op_At_Bar
       @u0
       @x1
       (FStar.Seq.Base.create @u0 @x1 (BoxInt 1) @x2)
       (FStar.Seq.Base.seq_of_list @u0 @x1 @x3))))
    :pattern ((FStar.Seq.Base.seq_of_list @u0 @x1 (Prims.Cons @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_seq_of_list_cons))
  :named lemma_FStar.Seq.Base.lemma_seq_of_list_cons))
; Lemma: FStar.Seq.Base.lemma_seq_of_seq_to_list
;;; Fact-ids: Name FStar.Seq.Base.lemma_seq_of_seq_to_list; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(70,11-70,43); use=FStar.Seq.Base.fsti(70,11-70,43)
     (= (FStar.Seq.Base.seq_of_list @u0 @x1 (FStar.Seq.Base.seq_to_list @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Seq.Base.seq_of_list @u0 @x1 (FStar.Seq.Base.seq_to_list @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Base.lemma_seq_of_seq_to_list))
  :named lemma_FStar.Seq.Base.lemma_seq_of_seq_to_list))
; Lemma: FStar.Seq.Base.lemma_seq_to_seq_of_list
;;; Fact-ids: Name FStar.Seq.Base.lemma_seq_to_seq_of_list; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(76,11-76,43); use=FStar.Seq.Base.fsti(76,11-76,43)
     (= (FStar.Seq.Base.seq_to_list @u0 @x1 (FStar.Seq.Base.seq_of_list @u0 @x1 @x2)) @x2))
    :pattern ((FStar.Seq.Base.seq_to_list @u0 @x1 (FStar.Seq.Base.seq_of_list @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Base.lemma_seq_to_seq_of_list))
  :named lemma_FStar.Seq.Base.lemma_seq_to_seq_of_list))
; Lemma: FStar.Seq.Properties.lemma_seq_of_list_index
;;; Fact-ids: Name FStar.Seq.Properties.lemma_seq_of_list_index; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(633,19-633,66); use=FStar.Seq.Properties.fsti(633,19-633,66)
     (=
      (FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.seq_of_list @u0 @x1 @x2) @x3)
      (FStar.List.Tot.Base.index.fuel_instrumented ZFuel @u0 @x1 @x2 @x3)))
    :pattern ((FStar.Seq.Base.index @u0 @x1 (FStar.Seq.Base.seq_of_list @u0 @x1 @x2) @x3))
    :qid lemma_FStar.Seq.Properties.lemma_seq_of_list_index))
  :named lemma_FStar.Seq.Properties.lemma_seq_of_list_index))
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
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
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
;;; Fact-ids: Name FStar.FunctionalQueue.queue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(37,15-37,75); use=FStar.FunctionalQueue.fst(37,15-37,75)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u2 @x3))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2 @u2 @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x3)))
      ;; def=FStar.FunctionalQueue.fst(37,35-37,74); use=FStar.FunctionalQueue.fst(37,35-37,74)
      (implies
       ;; def=FStar.FunctionalQueue.fst(37,35-37,52); use=FStar.FunctionalQueue.fst(37,35-37,52)
       (BoxBool_proj_0
        (FStar.List.Tot.Base.isEmpty
         @u2
         @x3
         (FStar.Pervasives.Native.fst @u2 @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x3) @x1)))
       ;; def=FStar.FunctionalQueue.fst(37,57-37,74); use=FStar.FunctionalQueue.fst(37,57-37,74)
       (BoxBool_proj_0
        (FStar.List.Tot.Base.isEmpty
         @u2
         @x3
         (FStar.Pervasives.Native.snd @u2 @u2 (Prims.list @u2 @x3) (Prims.list @u2 @x3) @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2))
  :named refinement_interpretation_Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2))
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
;;; Fact-ids: Name FStar.List.Tot.Properties.lemma_index_memP; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(42,42-42,63); use=FStar.List.Tot.Properties.fsti(42,42-42,63)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Properties.fsti(42,49-42,61); use=FStar.List.Tot.Properties.fsti(42,49-42,61)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0 (FStar.List.Tot.Base.length.fuel_instrumented ZFuel @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
  :named refinement_interpretation_Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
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
;;; Fact-ids: Name FStar.Seq.Base.seq_to_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(28,42-28,79); use=FStar.Seq.Base.fsti(28,42-28,79)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_97286b406018c8659cdb053df840f284 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=FStar.Seq.Base.fsti(28,52-28,77); use=FStar.Seq.Base.fsti(28,52-28,77)
      (= (FStar.List.Tot.Base.length @u2 @x3 @x1) (FStar.Seq.Base.length @u2 @x3 @x4))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_97286b406018c8659cdb053df840f284 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_97286b406018c8659cdb053df840f284))
  :named refinement_interpretation_Tm_refine_97286b406018c8659cdb053df840f284))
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
;;; Fact-ids: Name FStar.Seq.Base.seq_of_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(30,43-30,79); use=FStar.Seq.Base.fsti(30,43-30,79)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Base.fsti(30,52-30,77); use=FStar.Seq.Base.fsti(30,52-30,77)
      (= (FStar.List.Tot.Base.length @u2 @x3 @x4) (FStar.Seq.Base.length @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_b21f98b6ca50013c6e539e770c013c08))
  :named refinement_interpretation_Tm_refine_b21f98b6ca50013c6e539e770c013c08))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,29-90,50); use=FStar.List.Tot.Base.fst(90,29-90,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.List.Tot.Base.fst(90,36-90,48); use=FStar.List.Tot.Base.fst(90,36-90,48)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.List.Tot.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_f3a1334d3b10190c1395939660b6a4d8))
  :named refinement_interpretation_Tm_refine_f3a1334d3b10190c1395939660b6a4d8))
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
;;; Fact-ids: Name FStar.Seq.Base.index; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(32,34-32,53); use=FStar.Seq.Base.fsti(32,34-32,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_160fe7faad9a466b3cae8455bac5be60 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
  :named refinement_kinding_Tm_refine_160fe7faad9a466b3cae8455bac5be60))
; refinement kinding
;;; Fact-ids: Name FStar.FunctionalQueue.queue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(37,15-37,75); use=FStar.FunctionalQueue.fst(37,15-37,75)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u0 @x1) (Tm_type (U_max @u0 @u0)))
    :pattern
     ((HasType (Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2 @u0 @x1) (Tm_type (U_max @u0 @u0))))
    :qid refinement_kinding_Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2))
  :named refinement_kinding_Tm_refine_17b46bdfbee8b87fd86fcc4d30c00fe2))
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
;;; Fact-ids: Name FStar.List.Tot.Properties.lemma_index_memP; Namespace FStar.List.Tot.Properties
(assert
 (! ;; def=FStar.List.Tot.Properties.fsti(42,42-42,63); use=FStar.List.Tot.Properties.fsti(42,42-42,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
  :named refinement_kinding_Tm_refine_4aa966b05f915e7ec1e3d92a6793a1c3))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.seq_to_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(28,42-28,79); use=FStar.Seq.Base.fsti(28,42-28,79)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_97286b406018c8659cdb053df840f284 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_97286b406018c8659cdb053df840f284 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_97286b406018c8659cdb053df840f284))
  :named refinement_kinding_Tm_refine_97286b406018c8659cdb053df840f284))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Base.seq_of_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(30,43-30,79); use=FStar.Seq.Base.fsti(30,43-30,79)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b21f98b6ca50013c6e539e770c013c08))
  :named refinement_kinding_Tm_refine_b21f98b6ca50013c6e539e770c013c08))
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
; refinement kinding
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,29-90,50); use=FStar.List.Tot.Base.fst(90,29-90,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f3a1334d3b10190c1395939660b6a4d8))
  :named refinement_kinding_Tm_refine_f3a1334d3b10190c1395939660b6a4d8))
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
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (Prims.list @u1 @x2)))
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.index; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(90,8-90,13); use=FStar.List.Tot.Base.fst(90,8-90,13)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Tm_refine_f3a1334d3b10190c1395939660b6a4d8 @u1 @x2 @x3)))
     (HasType (FStar.List.Tot.Base.index.fuel_instrumented @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((FStar.List.Tot.Base.index.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.index.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.index.fuel_instrumented))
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
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.List.Tot.Base.rev_acc.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (Prims.list @u1 @x2)))
    :pattern ((FStar.List.Tot.Base.rev_acc.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.rev_acc.fuel_instrumented))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Calc.calc_pack; Namespace FStar.Calc
(assert
 (! ;; def=FStar.Calc.fsti(46,4-46,13); use=FStar.Calc.fsti(46,4-46,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 (FStar.Preorder.relation @u0 @x1)))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (FStar.Calc.calc_pack @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Calc.calc_pack @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Calc.calc_pack))
  :named typing_FStar.Calc.calc_pack))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.empty; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(39,4-39,9); use=FStar.FunctionalQueue.fst(39,4-39,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.FunctionalQueue.empty @u0 @x1) (FStar.FunctionalQueue.queue @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.empty @u0 @x1))
    :qid typing_FStar.FunctionalQueue.empty))
  :named typing_FStar.FunctionalQueue.empty))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.equal; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(59,4-59,9); use=FStar.FunctionalQueue.fst(59,4-59,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1))
      (HasType @x3 (FStar.FunctionalQueue.queue @u0 @x1)))
     (HasType (FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.FunctionalQueue.equal @u0 @x1 @x2 @x3))
    :qid typing_FStar.FunctionalQueue.equal))
  :named typing_FStar.FunctionalQueue.equal))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.queue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(37,5-37,10); use=FStar.FunctionalQueue.fst(37,5-37,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.FunctionalQueue.queue @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.FunctionalQueue.queue @u0 @x1))
    :qid typing_FStar.FunctionalQueue.queue))
  :named typing_FStar.FunctionalQueue.queue))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.queue_of_list; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(48,4-48,17); use=FStar.FunctionalQueue.fst(48,4-48,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType
      (FStar.FunctionalQueue.queue_of_list @u0 @x1 @x2)
      (FStar.FunctionalQueue.queue @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.queue_of_list @u0 @x1 @x2))
    :qid typing_FStar.FunctionalQueue.queue_of_list))
  :named typing_FStar.FunctionalQueue.queue_of_list))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.queue_of_seq; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(56,4-56,16); use=FStar.FunctionalQueue.fst(56,4-56,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.FunctionalQueue.queue_of_seq @u0 @x1 @x2) (FStar.FunctionalQueue.queue @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.queue_of_seq @u0 @x1 @x2))
    :qid typing_FStar.FunctionalQueue.queue_of_seq))
  :named typing_FStar.FunctionalQueue.queue_of_seq))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.queue_to_list; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(42,4-42,17); use=FStar.FunctionalQueue.fst(42,4-42,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1)))
     (HasType (FStar.FunctionalQueue.queue_to_list @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.queue_to_list @u0 @x1 @x2))
    :qid typing_FStar.FunctionalQueue.queue_to_list))
  :named typing_FStar.FunctionalQueue.queue_to_list))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.queue_to_seq; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(53,4-53,16); use=FStar.FunctionalQueue.fst(53,4-53,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1)))
     (HasType (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2))
    :qid typing_FStar.FunctionalQueue.queue_to_seq))
  :named typing_FStar.FunctionalQueue.queue_to_seq))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.append))
  :named typing_FStar.List.Tot.Base.append))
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
;;; Fact-ids: Name FStar.List.Tot.Base.isEmpty; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(32,4-32,11); use=FStar.List.Tot.Base.fst(32,4-32,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.isEmpty @u0 @x1 @x2) Prims.bool))
    :pattern ((FStar.List.Tot.Base.isEmpty @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.isEmpty))
  :named typing_FStar.List.Tot.Base.isEmpty))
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
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.op_At))
  :named typing_FStar.List.Tot.Base.op_At))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.rev; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(115,4-115,7); use=FStar.List.Tot.Base.fst(115,4-115,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.rev @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.rev @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.rev))
  :named typing_FStar.List.Tot.Base.rev))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(108,8-108,15); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.rev_acc @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.rev_acc))
  :named typing_FStar.List.Tot.Base.rev_acc))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.snoc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(137,4-137,8); use=FStar.List.Tot.Base.fst(137,4-137,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Pervasives.Native.tuple2 @u0 @u0 (Prims.list @u0 @x1) @x1)))
     (HasType (FStar.List.Tot.Base.snoc @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.snoc @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.snoc))
  :named typing_FStar.List.Tot.Base.snoc))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.tail; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(46,4-46,8); use=FStar.List.Tot.Base.fst(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.tail @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.tail @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.tail))
  :named typing_FStar.List.Tot.Base.tail))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.tl; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(53,4-53,6); use=FStar.List.Tot.Base.fst(53,4-53,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1)))
     (HasType (FStar.List.Tot.Base.tl @u0 @x1 @x2) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.tl @u0 @x1 @x2))
    :qid typing_FStar.List.Tot.Base.tl))
  :named typing_FStar.List.Tot.Base.tl))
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
;;; Fact-ids: Name FStar.Preorder.relation; Namespace FStar.Preorder
(assert
 (! ;; def=FStar.Preorder.fst(20,5-20,13); use=FStar.Preorder.fst(20,5-20,13)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Preorder.relation @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Preorder.relation @u0 @x1))
    :qid typing_FStar.Preorder.relation))
  :named typing_FStar.Preorder.relation))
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
;;; Fact-ids: Name FStar.Seq.Base.op_At_Bar; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(62,4-62,13); use=FStar.Seq.Base.fsti(62,4-62,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.op_At_Bar @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.op_At_Bar @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.op_At_Bar))
  :named typing_FStar.Seq.Base.op_At_Bar))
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
;;; Fact-ids: Name FStar.Seq.Base.seq_of_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(30,4-30,15); use=FStar.Seq.Base.fsti(30,4-30,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     (HasType
      (FStar.Seq.Base.seq_of_list @u0 @x1 @x2)
      (Tm_refine_b21f98b6ca50013c6e539e770c013c08 @u0 @x1 @x2)))
    :pattern ((FStar.Seq.Base.seq_of_list @u0 @x1 @x2))
    :qid typing_FStar.Seq.Base.seq_of_list))
  :named typing_FStar.Seq.Base.seq_of_list))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.seq_to_list; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(28,4-28,15); use=FStar.Seq.Base.fsti(28,4-28,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType
      (FStar.Seq.Base.seq_to_list @u0 @x1 @x2)
      (Tm_refine_97286b406018c8659cdb053df840f284 @u0 @x1 @x2)))
    :pattern ((FStar.Seq.Base.seq_to_list @u0 @x1 @x2))
    :qid typing_FStar.Seq.Base.seq_to_list))
  :named typing_FStar.Seq.Base.seq_to_list))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.snoc; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(316,4-316,8); use=FStar.Seq.Properties.fsti(316,4-316,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Seq.Base.seq @u0 @x1)) (HasType @x3 @x1))
     (HasType (FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Properties.snoc @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Properties.snoc))
  :named typing_FStar.Seq.Properties.snoc))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
(declare-fun uu___860 () Universe)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; x7: seq a -> y8: seq a -> prop
(declare-fun Tm_arrow_cafce16aaf16257258945af2b56b75fa (Universe Term) Term)
; kinding_Tm_arrow_cafce16aaf16257258945af2b56b75fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalQueue.fst(140,35-140,40); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_cafce16aaf16257258945af2b56b75fa))
  :named kinding_Tm_arrow_cafce16aaf16257258945af2b56b75fa))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalQueue.fst(140,35-140,40); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u2 @x3)))
    :qid FStar.FunctionalQueue_pre_typing_Tm_arrow_cafce16aaf16257258945af2b56b75fa))
  :named FStar.FunctionalQueue_pre_typing_Tm_arrow_cafce16aaf16257258945af2b56b75fa))
; interpretation_Tm_arrow_cafce16aaf16257258945af2b56b75fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalQueue.fst(140,35-140,40); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u1 @x2))
     (and
      ;; def=FStar.FunctionalQueue.fst(140,35-140,40); use=FStar.FunctionalQueue.fst(139,2-149,3)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (FStar.Seq.Base.seq @u1 @x2)) (HasType @x4 (FStar.Seq.Base.seq @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.FunctionalQueue_interpretation_Tm_arrow_cafce16aaf16257258945af2b56b75fa.1))
      (IsTotFun @x0)
      ;; def=FStar.FunctionalQueue.fst(140,35-140,40); use=FStar.FunctionalQueue.fst(139,2-149,3)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (FStar.Seq.Base.seq @u1 @x2)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.FunctionalQueue_interpretation_Tm_arrow_cafce16aaf16257258945af2b56b75fa.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u1 @x2)))
    :qid FStar.FunctionalQueue_interpretation_Tm_arrow_cafce16aaf16257258945af2b56b75fa))
  :named FStar.FunctionalQueue_interpretation_Tm_arrow_cafce16aaf16257258945af2b56b75fa))
(declare-fun Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 (Universe Term) Term)
; typing_Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalQueue.fst(141,4-141,6); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u0 @x1)
     (Tm_arrow_cafce16aaf16257258945af2b56b75fa @u0 @x1))
    :pattern ((Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u0 @x1))
    :qid typing_Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262))
  :named typing_Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262))
; interpretation_Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262
;;; Fact-ids: 
(assert
 (! ;; def=FStar.FunctionalQueue.fst(141,4-141,6); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u2 @x3) @x0) @x1)
     (Prims.eq2 @u2 (FStar.Seq.Base.seq @u2 @x3) @x0 @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u2 @x3) @x0) @x1))
    :qid interpretation_Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262))
  :named interpretation_Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262))
; _: unit   -> squash (Calc.calc_pack [fun x7 y8 -> x7 == y8 <: prop]           (seq_of_list (L.snoc (b, x)))           (seq_of_list (b @ [x])))
(declare-fun Tm_arrow_817535bcd456a6992aecbd83e2eb21ff (Universe Term Term Term) Term)
; kinding_Tm_arrow_817535bcd456a6992aecbd83e2eb21ff
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_817535bcd456a6992aecbd83e2eb21ff @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_817535bcd456a6992aecbd83e2eb21ff @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_817535bcd456a6992aecbd83e2eb21ff))
  :named kinding_Tm_arrow_817535bcd456a6992aecbd83e2eb21ff))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_817535bcd456a6992aecbd83e2eb21ff @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_817535bcd456a6992aecbd83e2eb21ff @u2 @x3 @x4 @x5)))
    :qid FStar.FunctionalQueue_pre_typing_Tm_arrow_817535bcd456a6992aecbd83e2eb21ff))
  :named FStar.FunctionalQueue_pre_typing_Tm_arrow_817535bcd456a6992aecbd83e2eb21ff))
; interpretation_Tm_arrow_817535bcd456a6992aecbd83e2eb21ff
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_817535bcd456a6992aecbd83e2eb21ff @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.FunctionalQueue.fst(139,2-149,3)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Prims.squash
           (FStar.Calc.calc_pack
            @u1
            (FStar.Seq.Base.seq @u1 @x2)
            (Prims.Cons
             @u1
             (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2))
             (Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u1 @x2)
             (Prims.Nil @u1 (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2))))
            (FStar.Seq.Base.seq_of_list
             @u1
             @x2
             (FStar.List.Tot.Base.snoc
              @u1
              @x2
              (FStar.Pervasives.Native.Mktuple2 @u1 @u1 (Prims.list @u1 @x2) @x2 @x3 @x4)))
            (FStar.Seq.Base.seq_of_list
             @u1
             @x2
             (FStar.List.Tot.Base.op_At @u1 @x2 @x3 (Prims.Cons @u1 @x2 @x4 (Prims.Nil @u1 @x2))))))))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.FunctionalQueue_interpretation_Tm_arrow_817535bcd456a6992aecbd83e2eb21ff.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_817535bcd456a6992aecbd83e2eb21ff @u1 @x2 @x3 @x4)))
    :qid FStar.FunctionalQueue_interpretation_Tm_arrow_817535bcd456a6992aecbd83e2eb21ff))
  :named FStar.FunctionalQueue_interpretation_Tm_arrow_817535bcd456a6992aecbd83e2eb21ff))




; _: unit   -> squash (Calc.calc_pack [(fun x9 y10 -> x9 == y10 <: prop); fun x7 y8 -> x7 == y8 <: prop]           (seq_of_list (L.snoc (b, x)))           (append (seq_of_list b) (seq_of_list [x])))
(declare-fun Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8 (Universe Term Term Term) Term)
; kinding_Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8))
  :named kinding_Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8 @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8 @u2 @x3 @x4 @x5)))
    :qid FStar.FunctionalQueue_pre_typing_Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8))
  :named FStar.FunctionalQueue_pre_typing_Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8))
; interpretation_Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8 @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.FunctionalQueue.fst(139,2-149,3)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Prims.squash
           (FStar.Calc.calc_pack
            @u1
            (FStar.Seq.Base.seq @u1 @x2)
            (Prims.Cons
             @u1
             (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2))
             (Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u1 @x2)
             (Prims.Cons
              @u1
              (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2))
              (Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u1 @x2)
              (Prims.Nil @u1 (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2)))))
            (FStar.Seq.Base.seq_of_list
             @u1
             @x2
             (FStar.List.Tot.Base.snoc
              @u1
              @x2
              (FStar.Pervasives.Native.Mktuple2 @u1 @u1 (Prims.list @u1 @x2) @x2 @x3 @x4)))
            (FStar.Seq.Base.append
             @u1
             @x2
             (FStar.Seq.Base.seq_of_list @u1 @x2 @x3)
             (FStar.Seq.Base.seq_of_list @u1 @x2 (Prims.Cons @u1 @x2 @x4 (Prims.Nil @u1 @x2))))))))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.FunctionalQueue_interpretation_Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8 @u1 @x2 @x3 @x4)))
    :qid FStar.FunctionalQueue_interpretation_Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8))
  :named FStar.FunctionalQueue_interpretation_Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8))






; _: unit   -> squash (Calc.calc_pack [             (fun x11 y12 -> x11 == y12 <: prop);             (fun x9 y10 -> x9 == y10 <: prop);             fun x7 y8 -> x7 == y8 <: prop           ]           (seq_of_list (L.snoc (b, x)))           (append (seq_of_list b) (create 1 x)))
(declare-fun Tm_arrow_89016eb966254c15b713869cd0876e31 (Universe Term Term Term) Term)
; kinding_Tm_arrow_89016eb966254c15b713869cd0876e31
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_89016eb966254c15b713869cd0876e31 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_89016eb966254c15b713869cd0876e31 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_89016eb966254c15b713869cd0876e31))
  :named kinding_Tm_arrow_89016eb966254c15b713869cd0876e31))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_89016eb966254c15b713869cd0876e31 @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_89016eb966254c15b713869cd0876e31 @u2 @x3 @x4 @x5)))
    :qid FStar.FunctionalQueue_pre_typing_Tm_arrow_89016eb966254c15b713869cd0876e31))
  :named FStar.FunctionalQueue_pre_typing_Tm_arrow_89016eb966254c15b713869cd0876e31))
; interpretation_Tm_arrow_89016eb966254c15b713869cd0876e31
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.FunctionalQueue.fst(139,2-149,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_89016eb966254c15b713869cd0876e31 @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Calc.fsti(63,6-63,36); use=FStar.FunctionalQueue.fst(139,2-149,3)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Prims.squash
           (FStar.Calc.calc_pack
            @u1
            (FStar.Seq.Base.seq @u1 @x2)
            (Prims.Cons
             @u1
             (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2))
             (Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u1 @x2)
             (Prims.Cons
              @u1
              (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2))
              (Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u1 @x2)
              (Prims.Cons
               @u1
               (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2))
               (Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u1 @x2)
               (Prims.Nil @u1 (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2))))))
            (FStar.Seq.Base.seq_of_list
             @u1
             @x2
             (FStar.List.Tot.Base.snoc
              @u1
              @x2
              (FStar.Pervasives.Native.Mktuple2 @u1 @u1 (Prims.list @u1 @x2) @x2 @x3 @x4)))
            (FStar.Seq.Base.append
             @u1
             @x2
             (FStar.Seq.Base.seq_of_list @u1 @x2 @x3)
             (FStar.Seq.Base.create @u1 @x2 (BoxInt 1) @x4))))))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.FunctionalQueue_interpretation_Tm_arrow_89016eb966254c15b713869cd0876e31.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_89016eb966254c15b713869cd0876e31 @u1 @x2 @x3 @x4)))
    :qid FStar.FunctionalQueue_interpretation_Tm_arrow_89016eb966254c15b713869cd0876e31))
  :named FStar.FunctionalQueue_interpretation_Tm_arrow_89016eb966254c15b713869cd0876e31))








; _: unit   -> squash (Calc.calc_pack [             (fun x13 y14 -> x13 == y14 <: prop);             (fun x11 y12 -> x11 == y12 <: prop);             (fun x9 y10 -> x9 == y10 <: prop);             fun x7 y8 -> x7 == y8 <: prop           ]           (seq_of_list (L.snoc (b, x)))           (snoc (seq_of_list b) x))
(declare-fun Tm_arrow_dda8530634b60ec868382f3f7b644623 (Universe Term Term Term) Term)
; kinding_Tm_arrow_dda8530634b60ec868382f3f7b644623
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.FunctionalQueue.fst(137,1-149,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_dda8530634b60ec868382f3f7b644623 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_dda8530634b60ec868382f3f7b644623 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_dda8530634b60ec868382f3f7b644623))
  :named kinding_Tm_arrow_dda8530634b60ec868382f3f7b644623))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.FunctionalQueue.fst(137,1-149,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_dda8530634b60ec868382f3f7b644623 @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_dda8530634b60ec868382f3f7b644623 @u2 @x3 @x4 @x5)))
    :qid FStar.FunctionalQueue_pre_typing_Tm_arrow_dda8530634b60ec868382f3f7b644623))
  :named FStar.FunctionalQueue_pre_typing_Tm_arrow_dda8530634b60ec868382f3f7b644623))
; interpretation_Tm_arrow_dda8530634b60ec868382f3f7b644623
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.FunctionalQueue.fst(137,1-149,3)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dda8530634b60ec868382f3f7b644623 @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Calc.fsti(75,6-75,36); use=FStar.FunctionalQueue.fst(137,1-149,3)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 Prims.unit)
         (HasType
          (ApplyTT @x0 @x5)
          (Prims.squash
           (FStar.Calc.calc_pack
            @u1
            (FStar.Seq.Base.seq @u1 @x2)
            (Prims.Cons
             @u1
             (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2))
             (Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u1 @x2)
             (Prims.Cons
              @u1
              (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2))
              (Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u1 @x2)
              (Prims.Cons
               @u1
               (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2))
               (Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u1 @x2)
               (Prims.Cons
                @u1
                (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2))
                (Tm_abs_03bd030b62d8b2a817bee5b5cd1d7262 @u1 @x2)
                (Prims.Nil @u1 (FStar.Preorder.relation @u1 (FStar.Seq.Base.seq @u1 @x2)))))))
            (FStar.Seq.Base.seq_of_list
             @u1
             @x2
             (FStar.List.Tot.Base.snoc
              @u1
              @x2
              (FStar.Pervasives.Native.Mktuple2 @u1 @u1 (Prims.list @u1 @x2) @x2 @x3 @x4)))
            (FStar.Seq.Properties.snoc @u1 @x2 (FStar.Seq.Base.seq_of_list @u1 @x2 @x3) @x4)))))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.FunctionalQueue_interpretation_Tm_arrow_dda8530634b60ec868382f3f7b644623.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_dda8530634b60ec868382f3f7b644623 @u1 @x2 @x3 @x4)))
    :qid FStar.FunctionalQueue_interpretation_Tm_arrow_dda8530634b60ec868382f3f7b644623))
  :named FStar.FunctionalQueue_interpretation_Tm_arrow_dda8530634b60ec868382f3f7b644623))
; Encoding query formula : forall (a: Type) (x: a) (q: FStar.FunctionalQueue.queue a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.seq_of_list (FStar.List.Tot.Base.snoc (FStar.FunctionalQueue.queue_to_list q,
;               x)) ==
;         FStar.Seq.Properties.snoc (FStar.FunctionalQueue.queue_to_seq q) x ==>
;         p pure_result) ==>
;     (forall (b: Prims.list a).
;         FStar.FunctionalQueue.queue_to_list q == b ==>
;         (forall (_: Prims.unit).
;             (* - Could not prove post-condition *)
;             (forall (_: Prims.unit).
;                 (* - Could not prove post-condition *)
;                 (forall (_: Prims.unit).
;                     (* - Could not prove post-condition *)
;                     (forall (_: Prims.unit).
;                         (* - Could not prove post-condition *)
;                         forall (_: Prims.unit).
;                           (* - Could not prove post-condition *)
;                           FStar.Seq.Base.seq_of_list (FStar.List.Tot.Base.snoc (b, x)) ==
;                           FStar.Seq.Base.seq_of_list (b @ [x])) /\
;                     (forall (any_result:
;                         (_: Prims.unit
;                             -> Prims.squash (FStar.Calc.calc_pack [
;                                       fun x7 y8 -> x7 == y8 <: Prims.prop
;                                     ]
;                                     (FStar.Seq.Base.seq_of_list (FStar.List.Tot.Base.snoc (b, x)))
;                                     (FStar.Seq.Base.seq_of_list (b @ [x])))))
;                         (_: Prims.unit).
;                         (* - Could not prove post-condition *)
;                         forall (pure_result: Prims.unit).
;                           FStar.Seq.Base.equal (FStar.Seq.Base.seq_of_list (b @ [x]))
;                             (FStar.Seq.Base.append (FStar.Seq.Base.seq_of_list b)
;                                 (FStar.Seq.Base.seq_of_list [x])) ==>
;                           FStar.Seq.Base.seq_of_list (b @ [x]) ==
;                           FStar.Seq.Base.append (FStar.Seq.Base.seq_of_list b)
;                             (FStar.Seq.Base.seq_of_list [x]))) /\
;                 (forall (any_result:
;                     (_: Prims.unit
;                         -> Prims.squash (FStar.Calc.calc_pack [
;                                   (fun x9 y10 -> x9 == y10 <: Prims.prop);
;                                   fun x7 y8 -> x7 == y8 <: Prims.prop
;                                 ]
;                                 (FStar.Seq.Base.seq_of_list (FStar.List.Tot.Base.snoc (b, x)))
;                                 (FStar.Seq.Base.append (FStar.Seq.Base.seq_of_list b)
;                                     (FStar.Seq.Base.seq_of_list [x])))))
;                     (_: Prims.unit).
;                     (* - Could not prove post-condition *)
;                     FStar.Seq.Base.equal (FStar.Seq.Base.seq_of_list [x])
;                       (FStar.Seq.Base.create 1 x) /\
;                     (forall (pure_result: Prims.unit).
;                         FStar.Seq.Base.equal (FStar.Seq.Base.seq_of_list [x])
;                           (FStar.Seq.Base.create 1 x) ==>
;                         FStar.Seq.Base.append (FStar.Seq.Base.seq_of_list b)
;                           (FStar.Seq.Base.seq_of_list [x]) ==
;                         FStar.Seq.Base.append (FStar.Seq.Base.seq_of_list b)
;                           (FStar.Seq.Base.create 1 x)))) /\
;             (forall (any_result:
;                 (_: Prims.unit
;                     -> Prims.squash (FStar.Calc.calc_pack [
;                               (fun x11 y12 -> x11 == y12 <: Prims.prop);
;                               (fun x9 y10 -> x9 == y10 <: Prims.prop);
;                               fun x7 y8 -> x7 == y8 <: Prims.prop
;                             ]
;                             (FStar.Seq.Base.seq_of_list (FStar.List.Tot.Base.snoc (b, x)))
;                             (FStar.Seq.Base.append (FStar.Seq.Base.seq_of_list b)
;                                 (FStar.Seq.Base.create 1 x)))))
;                 (_: Prims.unit).
;                 (* - Could not prove post-condition *)
;                 FStar.Seq.Base.append (FStar.Seq.Base.seq_of_list b) (FStar.Seq.Base.create 1 x) ==
;                 FStar.Seq.Properties.snoc (FStar.Seq.Base.seq_of_list b) x)) /\
;         (forall (any_result:
;             (_: Prims.unit
;                 -> Prims.squash (FStar.Calc.calc_pack [
;                           (fun x13 y14 -> x13 == y14 <: Prims.prop);
;                           (fun x11 y12 -> x11 == y12 <: Prims.prop);
;                           (fun x9 y10 -> x9 == y10 <: Prims.prop);
;                           fun x7 y8 -> x7 == y8 <: Prims.prop
;                         ]
;                         (FStar.Seq.Base.seq_of_list (FStar.List.Tot.Base.snoc (b, x)))
;                         (FStar.Seq.Properties.snoc (FStar.Seq.Base.seq_of_list b) x)))).
;             FStar.Range.labeled FStar.Calc.fsti(80,37-80,50)
;               "Could not prove that this calc-chain is compatible"
;               (forall (x: FStar.Seq.Base.seq a) (y: FStar.Seq.Base.seq a).
;                   (exists (w: FStar.Seq.Base.seq a).
;                       (exists (w: FStar.Seq.Base.seq a).
;                           (exists (w: FStar.Seq.Base.seq a).
;                               (exists (w: FStar.Seq.Base.seq a). x == w /\ w == w) /\ w == w) /\
;                           w == w) /\ w == y) ==>
;                   x == y) /\
;             (forall (pure_result: Prims.unit).
;                 FStar.Seq.Base.seq_of_list (FStar.List.Tot.Base.snoc (b, x)) ==
;                 FStar.Seq.Properties.snoc (FStar.Seq.Base.seq_of_list b) x ==>
;                 p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_snoc_list_seq’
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
       (HasType @x0 (Tm_type uu___860))
       (HasType @x1 @x0)
       (HasType @x2 (FStar.FunctionalQueue.queue uu___860 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(137,1-149,3)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.FunctionalQueue.fst(136,12-136,87); use=FStar.FunctionalQueue.fst(137,1-149,3)
              (or
               label_2
               ;; def=FStar.FunctionalQueue.fst(136,12-136,87); use=FStar.FunctionalQueue.fst(137,1-149,3)
               (=
                (FStar.Seq.Base.seq_of_list
                 uu___860
                 @x0
                 (FStar.List.Tot.Base.snoc
                  uu___860
                  @x0
                  (FStar.Pervasives.Native.Mktuple2
                   uu___860
                   uu___860
                   (Prims.list uu___860 @x0)
                   @x0
                   (FStar.FunctionalQueue.queue_to_list uu___860 @x0 @x2)
                   @x1)))
                (FStar.Seq.Properties.snoc
                 uu___860
                 @x0
                 (FStar.FunctionalQueue.queue_to_seq uu___860 @x0 @x2)
                 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(137,1-149,3)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(137,1-149,3)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(137,1-149,3)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(137,1-149,3)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(137,1-149,3)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.list uu___860 @x0))
             ;; def=FStar.FunctionalQueue.fst(138,6-138,25); use=FStar.FunctionalQueue.fst(138,6-138,25)
             (= (FStar.FunctionalQueue.queue_to_list uu___860 @x0 @x2) @x4))
            ;; def=Prims.fst(427,77-427,89); use=FStar.FunctionalQueue.fst(137,1-149,3)
            (and
             ;; def=FStar.FunctionalQueue.fst(137,1-149,3); use=FStar.FunctionalQueue.fst(137,1-149,3)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 Prims.unit)
                ;; def=Prims.fst(427,77-427,89); use=FStar.FunctionalQueue.fst(139,2-149,3)
                (and
                 ;; def=FStar.FunctionalQueue.fst(139,2-149,3); use=FStar.FunctionalQueue.fst(139,2-149,3)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 Prims.unit)
                    ;; def=Prims.fst(427,77-427,89); use=FStar.FunctionalQueue.fst(139,2-149,3)
                    (and
                     ;; def=FStar.FunctionalQueue.fst(139,2-149,3); use=FStar.FunctionalQueue.fst(139,2-149,3)
                     (forall ((@x7 Term))
                      (! (implies
                        (HasType @x7 Prims.unit)
                        ;; def=Prims.fst(427,77-427,89); use=FStar.FunctionalQueue.fst(139,2-149,3)
                        (and
                         ;; def=FStar.FunctionalQueue.fst(139,2-149,3); use=FStar.FunctionalQueue.fst(139,2-149,3)
                         (forall ((@x8 Term))
                          (! (implies
                            (HasType @x8 Prims.unit)
                            ;; def=FStar.FunctionalQueue.fst(139,2-149,3); use=FStar.FunctionalQueue.fst(139,2-149,3)
                            (forall ((@x9 Term))
                             (! (implies
                               (HasType @x9 Prims.unit)
                               ;; def=FStar.FunctionalQueue.fst(141,4-141,6); use=FStar.FunctionalQueue.fst(141,9-141,11)
                               (or
                                label_3
                                ;; def=FStar.FunctionalQueue.fst(141,4-141,6); use=FStar.FunctionalQueue.fst(141,9-141,11)
                                (=
                                 (FStar.Seq.Base.seq_of_list
                                  uu___860
                                  @x0
                                  (FStar.List.Tot.Base.snoc
                                   uu___860
                                   @x0
                                   (FStar.Pervasives.Native.Mktuple2
                                    uu___860
                                    uu___860
                                    (Prims.list uu___860 @x0)
                                    @x0
                                    @x4
                                    @x1)))
                                 (FStar.Seq.Base.seq_of_list
                                  uu___860
                                  @x0
                                  (FStar.List.Tot.Base.op_At
                                   uu___860
                                   @x0
                                   @x4
                                   (Prims.Cons uu___860 @x0 @x1 (Prims.Nil uu___860 @x0)))))))
                              :qid @query.8)))
                           :qid @query.7))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalQueue.fst(139,2-149,3)
                         (forall ((@x8 Term))
                          (! (implies
                            (HasType
                             @x8
                             (Tm_arrow_817535bcd456a6992aecbd83e2eb21ff uu___860 @x0 @x4 @x1))
                            ;; def=FStar.FunctionalQueue.fst(139,2-149,3); use=FStar.FunctionalQueue.fst(139,2-149,3)
                            (forall ((@x9 Term))
                             (! (implies
                               (HasType @x9 Prims.unit)
                               ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(143,9-143,38)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.unit)
                                   ;; def=FStar.FunctionalQueue.fst(124,21-124,108); use=FStar.FunctionalQueue.fst(143,9-143,38)
                                   (Valid
                                    ;; def=FStar.FunctionalQueue.fst(124,21-124,108); use=FStar.FunctionalQueue.fst(143,9-143,38)
                                    (FStar.Seq.Base.equal
                                     uu___860
                                     @x0
                                     (FStar.Seq.Base.seq_of_list
                                      uu___860
                                      @x0
                                      (FStar.List.Tot.Base.append
                                       uu___860
                                       @x0
                                       @x4
                                       (Prims.Cons uu___860 @x0 @x1 (Prims.Nil uu___860 @x0))))
                                     (FStar.Seq.Base.append
                                      uu___860
                                      @x0
                                      (FStar.Seq.Base.seq_of_list uu___860 @x0 @x4)
                                      (FStar.Seq.Base.seq_of_list
                                       uu___860
                                       @x0
                                       (Prims.Cons uu___860 @x0 @x1 (Prims.Nil uu___860 @x0)))))))
                                  ;; def=FStar.FunctionalQueue.fst(143,4-143,6); use=FStar.FunctionalQueue.fst(143,9-143,44)
                                  (or
                                   label_4
                                   ;; def=FStar.FunctionalQueue.fst(143,4-143,6); use=FStar.FunctionalQueue.fst(143,9-143,44)
                                   (=
                                    (FStar.Seq.Base.seq_of_list
                                     uu___860
                                     @x0
                                     (FStar.List.Tot.Base.op_At
                                      uu___860
                                      @x0
                                      @x4
                                      (Prims.Cons uu___860 @x0 @x1 (Prims.Nil uu___860 @x0))))
                                    (FStar.Seq.Base.append
                                     uu___860
                                     @x0
                                     (FStar.Seq.Base.seq_of_list uu___860 @x0 @x4)
                                     (FStar.Seq.Base.seq_of_list
                                      uu___860
                                      @x0
                                      (Prims.Cons uu___860 @x0 @x1 (Prims.Nil uu___860 @x0)))))))
                                 :qid @query.11)))
                              :qid @query.10)))
                           :qid @query.9))))
                       :qid @query.6))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalQueue.fst(139,2-149,3)
                     (forall ((@x7 Term))
                      (! (implies
                        (HasType
                         @x7
                         (Tm_arrow_cc4e849496ea70b2e7eff0f8f65faba8 uu___860 @x0 @x4 @x1))
                        ;; def=FStar.FunctionalQueue.fst(139,2-149,3); use=FStar.FunctionalQueue.fst(139,2-149,3)
                        (forall ((@x8 Term))
                         (! (implies
                           (HasType @x8 Prims.unit)
                           ;; def=Prims.fst(409,29-409,97); use=FStar.FunctionalQueue.fst(145,9-145,15)
                           (and
                            ;; def=FStar.FunctionalQueue.fst(145,16-145,62); use=FStar.FunctionalQueue.fst(145,9-145,15)
                            (or
                             label_5
                             ;; def=FStar.FunctionalQueue.fst(145,16-145,62); use=FStar.FunctionalQueue.fst(145,9-145,15)
                             (Valid
                              ;; def=FStar.FunctionalQueue.fst(145,16-145,62); use=FStar.FunctionalQueue.fst(145,9-145,15)
                              (FStar.Seq.Base.equal
                               uu___860
                               @x0
                               (FStar.Seq.Base.seq_of_list
                                uu___860
                                @x0
                                (Prims.Cons uu___860 @x0 @x1 (Prims.Nil uu___860 @x0)))
                               (FStar.Seq.Base.create uu___860 @x0 (BoxInt 1) @x1))))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(145,9-145,15)
                            (forall ((@x9 Term))
                             (! (implies
                               (and
                                (HasType @x9 Prims.unit)
                                ;; def=FStar.FunctionalQueue.fst(145,16-145,62); use=FStar.FunctionalQueue.fst(145,9-145,15)
                                (Valid
                                 ;; def=FStar.FunctionalQueue.fst(145,16-145,62); use=FStar.FunctionalQueue.fst(145,9-145,15)
                                 (FStar.Seq.Base.equal
                                  uu___860
                                  @x0
                                  (FStar.Seq.Base.seq_of_list
                                   uu___860
                                   @x0
                                   (Prims.Cons uu___860 @x0 @x1 (Prims.Nil uu___860 @x0)))
                                  (FStar.Seq.Base.create uu___860 @x0 (BoxInt 1) @x1))))
                               ;; def=FStar.FunctionalQueue.fst(145,4-145,6); use=FStar.FunctionalQueue.fst(145,9-145,62)
                               (or
                                label_6
                                ;; def=FStar.FunctionalQueue.fst(145,4-145,6); use=FStar.FunctionalQueue.fst(145,9-145,62)
                                (=
                                 (FStar.Seq.Base.append
                                  uu___860
                                  @x0
                                  (FStar.Seq.Base.seq_of_list uu___860 @x0 @x4)
                                  (FStar.Seq.Base.seq_of_list
                                   uu___860
                                   @x0
                                   (Prims.Cons uu___860 @x0 @x1 (Prims.Nil uu___860 @x0))))
                                 (FStar.Seq.Base.append
                                  uu___860
                                  @x0
                                  (FStar.Seq.Base.seq_of_list uu___860 @x0 @x4)
                                  (FStar.Seq.Base.create uu___860 @x0 (BoxInt 1) @x1)))))
                              :qid @query.14))))
                          :qid @query.13)))
                       :qid @query.12))))
                   :qid @query.5))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalQueue.fst(139,2-149,3)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Tm_arrow_89016eb966254c15b713869cd0876e31 uu___860 @x0 @x4 @x1))
                    ;; def=FStar.FunctionalQueue.fst(139,2-149,3); use=FStar.FunctionalQueue.fst(139,2-149,3)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 Prims.unit)
                       ;; def=FStar.FunctionalQueue.fst(147,4-147,6); use=FStar.FunctionalQueue.fst(147,7-147,10)
                       (or
                        label_7
                        ;; def=FStar.FunctionalQueue.fst(147,4-147,6); use=FStar.FunctionalQueue.fst(147,7-147,10)
                        (=
                         (FStar.Seq.Base.append
                          uu___860
                          @x0
                          (FStar.Seq.Base.seq_of_list uu___860 @x0 @x4)
                          (FStar.Seq.Base.create uu___860 @x0 (BoxInt 1) @x1))
                         (FStar.Seq.Properties.snoc
                          uu___860
                          @x0
                          (FStar.Seq.Base.seq_of_list uu___860 @x0 @x4)
                          @x1))))
                      :qid @query.16)))
                   :qid @query.15))))
               :qid @query.4))
             ;; def=Prims.fst(419,66-419,102); use=FStar.FunctionalQueue.fst(137,1-149,3)
             (forall ((@x5 Term))
              (! (implies
                (HasType @x5 (Tm_arrow_dda8530634b60ec868382f3f7b644623 uu___860 @x0 @x4 @x1))
                ;; def=Prims.fst(409,29-409,97); use=FStar.FunctionalQueue.fst(137,1-149,3)
                (and
                 ;; def=FStar.Calc.fsti(43,4-43,55); use=FStar.Calc.fsti(43,4-43,55)
                 (forall ((@x6 Term) (@x7 Term))
                  (! (implies
                    (and
                     (HasType @x6 (FStar.Seq.Base.seq uu___860 @x0))
                     (HasType @x7 (FStar.Seq.Base.seq uu___860 @x0))
                     ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                     (exists ((@x8 Term))
                      (! (and
                        (HasType @x8 (FStar.Seq.Base.seq uu___860 @x0))
                        ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                        (exists ((@x9 Term))
                         (! (and
                           (HasType @x9 (FStar.Seq.Base.seq uu___860 @x0))
                           ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                           (exists ((@x10 Term))
                            (! (and
                              (HasType @x10 (FStar.Seq.Base.seq uu___860 @x0))
                              ;; def=FStar.Calc.fsti(38,16-38,65); use=FStar.Calc.fsti(38,16-38,65)
                              (exists ((@x11 Term))
                               (! (and
                                 (HasType @x11 (FStar.Seq.Base.seq uu___860 @x0))
                                 ;; def=FStar.Calc.fsti(36,12-36,18); use=FStar.Calc.fsti(36,12-36,18)
                                 (= @x6 @x11)
                                 ;; def=FStar.FunctionalQueue.fst(141,4-141,6); use=FStar.FunctionalQueue.fst(137,1-149,3)
                                 (= @x11 @x10))
                                :qid @query.22))
                              ;; def=FStar.FunctionalQueue.fst(143,4-143,6); use=FStar.FunctionalQueue.fst(137,1-149,3)
                              (= @x10 @x9))
                             :qid @query.21))
                           ;; def=FStar.FunctionalQueue.fst(145,4-145,6); use=FStar.FunctionalQueue.fst(137,1-149,3)
                           (= @x9 @x8))
                          :qid @query.20))
                        ;; def=FStar.FunctionalQueue.fst(147,4-147,6); use=FStar.FunctionalQueue.fst(137,1-149,3)
                        (= @x8 @x7))
                       :qid @query.19)))
                    ;; def=FStar.FunctionalQueue.fst(139,7-139,11); use=FStar.FunctionalQueue.fst(137,1-149,3)
                    (or
                     label_8
                     ;; def=FStar.FunctionalQueue.fst(139,7-139,11); use=FStar.FunctionalQueue.fst(137,1-149,3)
                     (= @x6 @x7)))
                   :qid @query.18))
                 ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(137,1-149,3)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.unit)
                     ;; def=FStar.FunctionalQueue.fst(139,7-139,11); use=FStar.FunctionalQueue.fst(137,1-149,3)
                     (=
                      (FStar.Seq.Base.seq_of_list
                       uu___860
                       @x0
                       (FStar.List.Tot.Base.snoc
                        uu___860
                        @x0
                        (FStar.Pervasives.Native.Mktuple2
                         uu___860
                         uu___860
                         (Prims.list uu___860 @x0)
                         @x0
                         @x4
                         @x1)))
                      (FStar.Seq.Properties.snoc
                       uu___860
                       @x0
                       (FStar.Seq.Base.seq_of_list uu___860 @x0 @x4)
                       @x1)))
                    ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(137,1-149,3)
                    (Valid
                     ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(137,1-149,3)
                     (ApplyTT @x3 @x6)))
                   :qid @query.23))))
               :qid @query.17))))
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

; QUERY ID: (FStar.FunctionalQueue.lemma_snoc_list_seq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalQueue.enqueue (Universe Term Term Term) Term)
; Equation for FStar.FunctionalQueue.enqueue
;;; Fact-ids: Name FStar.FunctionalQueue.enqueue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(91,4-91,11); use=FStar.FunctionalQueue.fst(91,4-91,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.FunctionalQueue.enqueue @u0 @x1 @x2 @x3)
     (let
       ((@lb4 (FStar.Pervasives.Native.fst @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x3)))
      (ite
       (is-Prims.Nil @lb4)
       (FStar.Pervasives.Native.Mktuple2
        @u0
        @u0
        (Prims.list @u0 @x1)
        (Prims.list @u0 @x1)
        (Prims.Cons @u0 @x1 @x2 (Prims.Nil @u0 @x1))
        (Prims.Nil @u0 @x1))
       (FStar.Pervasives.Native.Mktuple2
        @u0
        @u0
        (Prims.list @u0 @x1)
        (Prims.list @u0 @x1)
        @lb4
        (Prims.Cons
         @u0
         @x1
         @x2
         (FStar.Pervasives.Native.snd @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x3))))))
    :pattern ((FStar.FunctionalQueue.enqueue @u0 @x1 @x2 @x3))
    :qid equation_FStar.FunctionalQueue.enqueue))
  :named equation_FStar.FunctionalQueue.enqueue))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.enqueue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(91,4-91,11); use=FStar.FunctionalQueue.fst(91,4-91,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.FunctionalQueue.queue @u0 @x1)))
     (HasType (FStar.FunctionalQueue.enqueue @u0 @x1 @x2 @x3) (FStar.FunctionalQueue.queue @u0 @x1)))
    :pattern ((FStar.FunctionalQueue.enqueue @u0 @x1 @x2 @x3))
    :qid typing_FStar.FunctionalQueue.enqueue))
  :named typing_FStar.FunctionalQueue.enqueue))
(push) ;; push{1
; universe local constant
(declare-fun uu___74 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: a) (q: FStar.FunctionalQueue.queue a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalQueue.queue_to_seq (FStar.FunctionalQueue.enqueue x q) ==
;         FStar.Seq.Properties.snoc (FStar.FunctionalQueue.queue_to_seq q) x ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         FStar.FunctionalQueue.queue_to_list (FStar.FunctionalQueue.enqueue x q) ==
;         FStar.List.Tot.Base.snoc (FStar.FunctionalQueue.queue_to_list q, x) ==>
;         (forall (pure_result: Prims.unit).
;             FStar.Seq.Base.seq_of_list (FStar.List.Tot.Base.snoc (FStar.FunctionalQueue.queue_to_list
;                     q,
;                   x)) ==
;             FStar.Seq.Properties.snoc (FStar.FunctionalQueue.queue_to_seq q) x ==>
;             p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_enqueue_ok’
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
       (HasType @x1 @x0)
       (HasType @x2 (FStar.FunctionalQueue.queue uu___74 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(153,6-154,31)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.FunctionalQueue.fst(152,12-152,71); use=FStar.FunctionalQueue.fst(153,6-154,31)
              (or
               label_2
               ;; def=FStar.FunctionalQueue.fst(152,12-152,71); use=FStar.FunctionalQueue.fst(153,6-154,31)
               (=
                (FStar.FunctionalQueue.queue_to_seq
                 uu___74
                 @x0
                 (FStar.FunctionalQueue.enqueue uu___74 @x0 @x1 @x2))
                (FStar.Seq.Properties.snoc
                 uu___74
                 @x0
                 (FStar.FunctionalQueue.queue_to_seq uu___74 @x0 @x2)
                 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(153,6-154,31)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(153,6-154,31)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(153,6-154,31)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(153,6-154,31)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(153,6-153,27)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.FunctionalQueue.fst(115,12-115,73); use=FStar.FunctionalQueue.fst(153,6-153,27)
             (=
              (FStar.FunctionalQueue.queue_to_list
               uu___74
               @x0
               (FStar.FunctionalQueue.enqueue uu___74 @x0 @x1 @x2))
              (FStar.List.Tot.Base.snoc
               uu___74
               @x0
               (FStar.Pervasives.Native.Mktuple2
                uu___74
                uu___74
                (Prims.list uu___74 @x0)
                @x0
                (FStar.FunctionalQueue.queue_to_list uu___74 @x0 @x2)
                @x1))))
            ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(154,8-154,27)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 Prims.unit)
                ;; def=FStar.FunctionalQueue.fst(136,12-136,87); use=FStar.FunctionalQueue.fst(154,8-154,27)
                (=
                 (FStar.Seq.Base.seq_of_list
                  uu___74
                  @x0
                  (FStar.List.Tot.Base.snoc
                   uu___74
                   @x0
                   (FStar.Pervasives.Native.Mktuple2
                    uu___74
                    uu___74
                    (Prims.list uu___74 @x0)
                    @x0
                    (FStar.FunctionalQueue.queue_to_list uu___74 @x0 @x2)
                    @x1)))
                 (FStar.Seq.Properties.snoc
                  uu___74
                  @x0
                  (FStar.FunctionalQueue.queue_to_seq uu___74 @x0 @x2)
                  @x1)))
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(154,8-154,27)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(154,8-154,27)
                (ApplyTT @x3 @x5)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FunctionalQueue.lemma_enqueue_ok, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalQueue.dequeue (Universe Term Term) Term)
(declare-fun FStar.FunctionalQueue.not_empty (Universe Term Term) Term)
(declare-fun FStar.Seq.Base.cons (Universe Term Term Term) Term)
(declare-fun FStar.Seq.Base.slice (Universe Term Term Term Term) Term)
(declare-fun FStar.Seq.Properties.head (Universe Term Term) Term)
(declare-fun FStar.Seq.Properties.tail (Universe Term Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_not (Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Tm_refine_1628fa8159c35bdaa68f121a383a6a00 (Universe Term Term) Term)
(declare-fun Tm_refine_1ba8fd8bb363097813064c67740b2de5 (Term Term Term) Term)
(declare-fun Tm_refine_2ba3c396db0f8da46e306c3240572295 (Universe Term Term Term) Term)
(declare-fun Tm_refine_35a0739c434508f48d0bb1d5cd5df9e8 (Term Term) Term)
(declare-fun Tm_refine_5542e74c2098708b2a57cce4179a9c2e (Universe Term Term Term) Term)
(declare-fun Tm_refine_5a92b6e4e7af9363bc35e43d9d7f3f13 (Universe Term Term Term) Term)
(declare-fun Tm_refine_7064271eb7f3fc9b65cf14c682686963 (Universe Term) Term)
(declare-fun Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 (Universe Term) Term)
(declare-fun Tm_refine_b9ca4cf05147d86d6eff56ccafdd09d0 (Universe Term Term Term) Term)
(declare-fun Tm_refine_ddd44b85040d1947cca83550b7e21966 (Term) Term)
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
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Nil @u0 @x1 @x2) (BoxBool (is-Prims.Nil @x2)))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid disc_equation_Prims.Nil))
  :named disc_equation_Prims.Nil))
; Equation for FStar.FunctionalQueue.dequeue
;;; Fact-ids: Name FStar.FunctionalQueue.dequeue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(97,4-97,11); use=FStar.FunctionalQueue.fst(97,4-97,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FunctionalQueue.dequeue @u0 @x1 @x2)
     (let
       ((@lb3 (FStar.Pervasives.Native.fst @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x2)))
      (ite
       (is-Prims.Cons @lb3)
       (let ((@lb4 (Prims.Cons_@tl @lb3)))
        (ite
         (is-Prims.Nil @lb4)
         (FStar.Pervasives.Native.Mktuple2
          @u0
          @u0
          @x1
          (FStar.FunctionalQueue.queue @u0 @x1)
          (Prims.Cons_@hd @lb3)
          (FStar.Pervasives.Native.Mktuple2
           @u0
           @u0
           (Prims.list @u0 @x1)
           (Prims.list @u0 @x1)
           (FStar.List.Tot.Base.rev
            @u0
            @x1
            (FStar.Pervasives.Native.snd @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x2))
           (Prims.Nil @u0 @x1)))
         (FStar.Pervasives.Native.Mktuple2
          @u0
          @u0
          @x1
          (FStar.FunctionalQueue.queue @u0 @x1)
          (Prims.Cons_@hd @lb3)
          (FStar.Pervasives.Native.Mktuple2
           @u0
           @u0
           (Prims.list @u0 @x1)
           (Prims.list @u0 @x1)
           (Prims.Cons_@tl @lb3)
           (FStar.Pervasives.Native.snd @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x2)))))
       Tm_unit)))
    :pattern ((FStar.FunctionalQueue.dequeue @u0 @x1 @x2))
    :qid equation_FStar.FunctionalQueue.dequeue))
  :named equation_FStar.FunctionalQueue.dequeue))
; Equation for FStar.FunctionalQueue.not_empty
;;; Fact-ids: Name FStar.FunctionalQueue.not_empty; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fsti(32,4-32,13); use=FStar.FunctionalQueue.fsti(32,4-32,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FunctionalQueue.not_empty @u0 @x1 @x2)
     (Prims.l_and
      (Prims.l_not
       (FStar.Seq.Base.equal
        @u0
        @x1
        (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2)
        (FStar.Seq.Base.empty @u0 @x1)))
      (Prims.b2t
       (Prims.op_GreaterThan
        (FStar.Seq.Base.length @u0 @x1 (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2))
        (BoxInt 0)))))
    :pattern ((FStar.FunctionalQueue.not_empty @u0 @x1 @x2))
    :qid equation_FStar.FunctionalQueue.not_empty))
  :named equation_FStar.FunctionalQueue.not_empty))
; Equation for FStar.Seq.Base.cons
;;; Fact-ids: Name FStar.Seq.Base.cons; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(60,4-60,8); use=FStar.Seq.Base.fsti(60,4-60,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Seq.Base.cons @u0 @x1 @x2 @x3)
     (FStar.Seq.Base.append @u0 @x1 (FStar.Seq.Base.create @u0 @x1 (BoxInt 1) @x2) @x3))
    :pattern ((FStar.Seq.Base.cons @u0 @x1 @x2 @x3))
    :qid equation_FStar.Seq.Base.cons))
  :named equation_FStar.Seq.Base.cons))
; Equation for FStar.Seq.Properties.head
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Seq.Properties.head @u0 @x1 @x2) (FStar.Seq.Base.index @u0 @x1 @x2 (BoxInt 0)))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.head))
  :named equation_FStar.Seq.Properties.head))
; Equation for FStar.Seq.Properties.tail
;;; Fact-ids: Name FStar.Seq.Properties.tail; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(42,4-42,8); use=FStar.Seq.Properties.fsti(42,4-42,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Seq.Properties.tail @u0 @x1 @x2)
     (FStar.Seq.Base.slice @u0 @x1 @x2 (BoxInt 1) (FStar.Seq.Base.length @u0 @x1 @x2)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 @x2))
    :qid equation_FStar.Seq.Properties.tail))
  :named equation_FStar.Seq.Properties.tail))
; Equation for Prims.l_not
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (= (Prims.l_not @x0) (Prims.l_imp @x0 Prims.l_False))
    :pattern ((Prims.l_not @x0))
    :qid equation_Prims.l_not))
  :named equation_Prims.l_not))
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; function token typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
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
; haseq for Tm_refine_2ba3c396db0f8da46e306c3240572295
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_2ba3c396db0f8da46e306c3240572295))
  :named haseqTm_refine_2ba3c396db0f8da46e306c3240572295))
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
; haseq for Tm_refine_5542e74c2098708b2a57cce4179a9c2e
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named haseqTm_refine_5542e74c2098708b2a57cce4179a9c2e))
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
; haseq for Tm_refine_7064271eb7f3fc9b65cf14c682686963
;;; Fact-ids: Name FStar.FunctionalQueue.dequeue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fsti(56,22-56,46); use=FStar.FunctionalQueue.fst(97,4-97,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.FunctionalQueue.queue @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1))))
    :qid haseqTm_refine_7064271eb7f3fc9b65cf14c682686963))
  :named haseqTm_refine_7064271eb7f3fc9b65cf14c682686963))
; haseq for Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Seq.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1))))
    :qid haseqTm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named haseqTm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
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
; haseq for Tm_refine_ddd44b85040d1947cca83550b7e21966
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0))))
    :qid haseqTm_refine_ddd44b85040d1947cca83550b7e21966))
  :named haseqTm_refine_ddd44b85040d1947cca83550b7e21966))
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
; not interpretation
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! (forall ((@x0 Term))
   (! (iff (not (Valid @x0)) (Valid (Prims.l_not @x0)))
    :pattern ((Prims.l_not @x0))
    :qid l_not-interp))
  :named l_not-interp))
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
; Lemma: FStar.Seq.Base.lemma_seq_to_list_cons
;;; Fact-ids: Name FStar.Seq.Base.lemma_seq_to_list_cons; Namespace FStar.Seq.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     ;; def=FStar.Seq.Base.fsti(88,11-88,55); use=FStar.Seq.Base.fsti(88,11-88,55)
     (=
      (FStar.Seq.Base.seq_to_list @u0 @x1 (FStar.Seq.Base.cons @u0 @x1 @x2 @x3))
      (Prims.Cons @u0 @x1 @x2 (FStar.Seq.Base.seq_to_list @u0 @x1 @x3))))
    :pattern ((FStar.Seq.Base.seq_to_list @u0 @x1 (FStar.Seq.Base.cons @u0 @x1 @x2 @x3)))
    :qid lemma_FStar.Seq.Base.lemma_seq_to_list_cons))
  :named lemma_FStar.Seq.Base.lemma_seq_to_list_cons))
; Lemma: FStar.Seq.Properties.cons_head_tail
;;; Fact-ids: Name FStar.Seq.Properties.cons_head_tail; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     ;; def=FStar.Seq.Properties.fsti(527,11-527,40); use=FStar.Seq.Properties.fsti(527,11-527,40)
     (=
      @x2
      (FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Properties.head @u0 @x1 @x2)
       (FStar.Seq.Properties.tail @u0 @x1 @x2))))
    :pattern
     ((FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Properties.head @u0 @x1 @x2)
       (FStar.Seq.Properties.tail @u0 @x1 @x2)))
    :qid lemma_FStar.Seq.Properties.cons_head_tail))
  :named lemma_FStar.Seq.Properties.cons_head_tail))
; Lemma: FStar.Seq.Properties.cons_index_slice
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x3 @x1 @x2))
      (HasType @x5 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x3)))
     ;; def=FStar.Seq.Properties.fsti(599,11-599,58); use=FStar.Seq.Properties.fsti(599,11-599,58)
     (=
      (FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Base.index @u0 @x1 @x2 @x3)
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x5 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :pattern
     ((FStar.Seq.Base.cons
       @u0
       @x1
       (FStar.Seq.Base.index @u0 @x1 @x2 @x3)
       (FStar.Seq.Base.slice @u0 @x1 @x2 @x5 @x4)))
    :qid lemma_FStar.Seq.Properties.cons_index_slice))
  :named lemma_FStar.Seq.Properties.cons_index_slice))
; Lemma: FStar.Seq.Properties.lemma_tail_slice
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Seq.Base.seq @u0 @x1))
      (HasType @x3 Prims.nat)
      (HasType @x4 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x3 @x1 @x2)))
     ;; def=FStar.Seq.Properties.fsti(279,11-279,52); use=FStar.Seq.Properties.fsti(279,11-279,52)
     (=
      (FStar.Seq.Properties.tail @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4))
      (FStar.Seq.Base.slice @u0 @x1 @x2 (Prims.op_Addition @x3 (BoxInt 1)) @x4)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 (FStar.Seq.Base.slice @u0 @x1 @x2 @x3 @x4)))
    :qid lemma_FStar.Seq.Properties.lemma_tail_slice))
  :named lemma_FStar.Seq.Properties.lemma_tail_slice))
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
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
;;; Fact-ids: Name Prims.op_LessThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(550,4-550,15); use=Prims.fst(550,4-550,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThan @x0 @x1) (BoxBool (< (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThan @x0 @x1))
    :qid primitive_Prims.op_LessThan))
  :named primitive_Prims.op_LessThan))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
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
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (BoxBool_proj_0 (Prims.op_LessThan @x3 @x1))
      (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x1 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_2ba3c396db0f8da46e306c3240572295))
  :named refinement_interpretation_Tm_refine_2ba3c396db0f8da46e306c3240572295))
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
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(595,11-595,16); use=FStar.Seq.Properties.fsti(595,11-595,16)
      (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 @x1))
      ;; def=FStar.Seq.Properties.fsti(595,20-595,33); use=FStar.Seq.Properties.fsti(595,20-595,33)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named refinement_interpretation_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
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
;;; Fact-ids: Name FStar.FunctionalQueue.dequeue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fsti(56,22-56,46); use=FStar.FunctionalQueue.fst(97,4-97,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.FunctionalQueue.queue @u2 @x3))
      ;; def=FStar.FunctionalQueue.fsti(56,33-56,44); use=FStar.FunctionalQueue.fst(97,4-97,11)
      (Valid
       ;; def=FStar.FunctionalQueue.fsti(56,33-56,44); use=FStar.FunctionalQueue.fst(97,4-97,11)
       (FStar.FunctionalQueue.not_empty @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_7064271eb7f3fc9b65cf14c682686963))
  :named refinement_interpretation_Tm_refine_7064271eb7f3fc9b65cf14c682686963))
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Seq.Base.seq @u2 @x3))
      ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.Seq.Properties.fsti(40,28-40,40)
      (> (BoxInt_proj_0 (FStar.Seq.Base.length @u2 @x3 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named refinement_interpretation_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Seq.Properties.fsti(596,9-596,17); use=FStar.Seq.Properties.fsti(596,9-596,17)
      (= @x1 (Prims.op_Addition @x2 (BoxInt 1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x2)))
    :qid refinement_interpretation_Tm_refine_ddd44b85040d1947cca83550b7e21966))
  :named refinement_interpretation_Tm_refine_ddd44b85040d1947cca83550b7e21966))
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
;;; Fact-ids: Name FStar.Seq.Properties.lemma_tail_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(276,53-276,82); use=FStar.Seq.Properties.fsti(276,53-276,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2ba3c396db0f8da46e306c3240572295 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2ba3c396db0f8da46e306c3240572295))
  :named refinement_kinding_Tm_refine_2ba3c396db0f8da46e306c3240572295))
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
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(595,2-595,36); use=FStar.Seq.Properties.fsti(595,2-595,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_5542e74c2098708b2a57cce4179a9c2e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
  :named refinement_kinding_Tm_refine_5542e74c2098708b2a57cce4179a9c2e))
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
;;; Fact-ids: Name FStar.FunctionalQueue.dequeue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fsti(56,22-56,46); use=FStar.FunctionalQueue.fst(97,4-97,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_7064271eb7f3fc9b65cf14c682686963))
  :named refinement_kinding_Tm_refine_7064271eb7f3fc9b65cf14c682686963))
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,19-40,42); use=FStar.Seq.Properties.fsti(40,19-40,42)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
  :named refinement_kinding_Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1))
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
; refinement kinding
;;; Fact-ids: Name FStar.Seq.Properties.cons_index_slice; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(596,2-596,19); use=FStar.Seq.Properties.fsti(596,2-596,19)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_ddd44b85040d1947cca83550b7e21966 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ddd44b85040d1947cca83550b7e21966))
  :named refinement_kinding_Tm_refine_ddd44b85040d1947cca83550b7e21966))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.dequeue; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(97,4-97,11); use=FStar.FunctionalQueue.fst(97,4-97,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1)))
     (HasType
      (FStar.FunctionalQueue.dequeue @u0 @x1 @x2)
      (FStar.Pervasives.Native.tuple2 @u0 @u0 @x1 (FStar.FunctionalQueue.queue @u0 @x1))))
    :pattern ((FStar.FunctionalQueue.dequeue @u0 @x1 @x2))
    :qid typing_FStar.FunctionalQueue.dequeue))
  :named typing_FStar.FunctionalQueue.dequeue))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.not_empty; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fsti(32,4-32,13); use=FStar.FunctionalQueue.fsti(32,4-32,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.FunctionalQueue.queue @u0 @x1)))
     (HasType (FStar.FunctionalQueue.not_empty @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.FunctionalQueue.not_empty @u0 @x1 @x2))
    :qid typing_FStar.FunctionalQueue.not_empty))
  :named typing_FStar.FunctionalQueue.not_empty))
; free var typing
;;; Fact-ids: Name FStar.Seq.Base.cons; Namespace FStar.Seq.Base
(assert
 (! ;; def=FStar.Seq.Base.fsti(60,4-60,8); use=FStar.Seq.Base.fsti(60,4-60,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 (FStar.Seq.Base.seq @u0 @x1)))
     (HasType (FStar.Seq.Base.cons @u0 @x1 @x2 @x3) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Base.cons @u0 @x1 @x2 @x3))
    :qid typing_FStar.Seq.Base.cons))
  :named typing_FStar.Seq.Base.cons))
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
;;; Fact-ids: Name FStar.Seq.Properties.head; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(40,4-40,8); use=FStar.Seq.Properties.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (HasType (FStar.Seq.Properties.head @u0 @x1 @x2) @x1))
    :pattern ((FStar.Seq.Properties.head @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.head))
  :named typing_FStar.Seq.Properties.head))
; free var typing
;;; Fact-ids: Name FStar.Seq.Properties.tail; Namespace FStar.Seq.Properties
(assert
 (! ;; def=FStar.Seq.Properties.fsti(42,4-42,8); use=FStar.Seq.Properties.fsti(42,4-42,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_b941dbc92f527a1ccce4d1a02373e9c1 @u0 @x1)))
     (HasType (FStar.Seq.Properties.tail @u0 @x1 @x2) (FStar.Seq.Base.seq @u0 @x1)))
    :pattern ((FStar.Seq.Properties.tail @u0 @x1 @x2))
    :qid typing_FStar.Seq.Properties.tail))
  :named typing_FStar.Seq.Properties.tail))
; free var typing
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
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
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.l_not @x0) Prims.prop))
    :pattern ((Prims.l_not @x0))
    :qid typing_Prims.l_not))
  :named typing_Prims.l_not))
; free var typing
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid typing_Prims.op_GreaterThan))
  :named typing_Prims.op_GreaterThan))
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
; universe local constant
(declare-fun uu___245 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (q: FStar.FunctionalQueue.queue a {FStar.FunctionalQueue.not_empty q}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Pervasives.Native.fst (FStar.FunctionalQueue.dequeue q) ::
;         FStar.FunctionalQueue.queue_to_list (FStar.Pervasives.Native.snd (FStar.FunctionalQueue.dequeue
;                   q)) ==
;         FStar.FunctionalQueue.queue_to_list q ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (match FStar.FunctionalQueue.queue_to_list q with
;           | [] ->
;             FStar.Seq.Base.equal (FStar.Seq.Base.seq_of_list (FStar.FunctionalQueue.queue_to_list q)
;               )
;               seq![]
;           | hd :: tl ->
;             FStar.Seq.Base.seq_of_list (FStar.FunctionalQueue.queue_to_list q) ==
;             FStar.Seq.Base.cons hd (FStar.Seq.Base.seq_of_list tl) /\
;             FStar.Seq.Properties.head (FStar.Seq.Base.seq_of_list (FStar.FunctionalQueue.queue_to_list
;                       q)) ==
;             hd /\
;             FStar.Seq.Properties.tail (FStar.Seq.Base.seq_of_list (FStar.FunctionalQueue.queue_to_list
;                       q)) ==
;             FStar.Seq.Base.seq_of_list tl) ==>
;         (forall (b: Prims.list a).
;             FStar.Pervasives.Native.fst q == b ==>
;             (~(Cons? b) ==> Prims.l_False) /\
;             (forall (b: a) (b: Prims.list a).
;                 b == b :: b ==>
;                 (forall (k: Prims.pure_post Prims.unit).
;                     (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;                     (b == [] ==>
;                       (forall (pure_result: Prims.unit).
;                           FStar.List.Tot.Base.rev (FStar.Pervasives.Native.snd q) @ [] ==
;                           FStar.List.Tot.Base.rev (FStar.Pervasives.Native.snd q) ==>
;                           k pure_result)) /\
;                     (~(Nil? b) ==>
;                       (forall (b: Prims.list a).
;                           b == b ==>
;                           (forall (pure_result: Prims.unit).
;                               [b] @ b @ FStar.List.Tot.Base.rev (FStar.Pervasives.Native.snd q) ==
;                               ([b] @ b) @ FStar.List.Tot.Base.rev (FStar.Pervasives.Native.snd q) ==>
;                               k pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_dequeue_ok_list’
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
      (and
       (HasType @x0 (Tm_type uu___245))
       (HasType @x1 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 uu___245 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(158,6-162,51)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.FunctionalQueue.fst(157,12-157,83); use=FStar.FunctionalQueue.fst(158,6-162,51)
              (or
               label_2
               ;; def=FStar.FunctionalQueue.fst(157,12-157,83); use=FStar.FunctionalQueue.fst(158,6-162,51)
               (=
                (Prims.Cons
                 uu___245
                 @x0
                 (FStar.Pervasives.Native.fst
                  uu___245
                  uu___245
                  @x0
                  (FStar.FunctionalQueue.queue uu___245 @x0)
                  (FStar.FunctionalQueue.dequeue uu___245 @x0 @x1))
                 (FStar.FunctionalQueue.queue_to_list
                  uu___245
                  @x0
                  (FStar.Pervasives.Native.snd
                   uu___245
                   uu___245
                   @x0
                   (FStar.FunctionalQueue.queue uu___245 @x0)
                   (FStar.FunctionalQueue.dequeue uu___245 @x0 @x1))))
                (FStar.FunctionalQueue.queue_to_list uu___245 @x0 @x1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(158,6-162,51)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(158,6-162,51)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(158,6-162,51)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(158,6-162,51)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(158,6-158,33)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             (let ((@lb4 (FStar.FunctionalQueue.queue_to_list uu___245 @x0 @x1)))
              (ite
               (is-Prims.Nil @lb4)
               ;; def=FStar.Seq.Properties.fsti(432,30-432,47); use=FStar.FunctionalQueue.fst(158,6-158,33)
               (Valid
                ;; def=FStar.Seq.Properties.fsti(432,30-432,47); use=FStar.FunctionalQueue.fst(158,6-158,33)
                (FStar.Seq.Base.equal
                 uu___245
                 @x0
                 (FStar.Seq.Base.seq_of_list
                  uu___245
                  @x0
                  (FStar.FunctionalQueue.queue_to_list uu___245 @x0 @x1))
                 (FStar.Seq.Base.empty uu___245 @x0)))
               (ite
                (is-Prims.Cons @lb4)
                ;; def=FStar.Seq.Properties.fsti(433,31-434,57); use=FStar.FunctionalQueue.fst(158,6-158,33)
                (and
                 ;; def=FStar.Seq.Properties.fsti(433,31-433,60); use=FStar.FunctionalQueue.fst(158,6-158,33)
                 (=
                  (FStar.Seq.Base.seq_of_list
                   uu___245
                   @x0
                   (FStar.FunctionalQueue.queue_to_list uu___245 @x0 @x1))
                  (FStar.Seq.Base.cons
                   uu___245
                   @x0
                   (Prims.Cons_@hd @lb4)
                   (FStar.Seq.Base.seq_of_list uu___245 @x0 (Prims.Cons_@tl @lb4))))
                 ;; def=FStar.Seq.Properties.fsti(434,15-434,27); use=FStar.FunctionalQueue.fst(158,6-158,33)
                 (=
                  (FStar.Seq.Properties.head
                   uu___245
                   @x0
                   (FStar.Seq.Base.seq_of_list
                    uu___245
                    @x0
                    (FStar.FunctionalQueue.queue_to_list uu___245 @x0 @x1)))
                  (Prims.Cons_@hd @lb4))
                 ;; def=FStar.Seq.Properties.fsti(434,31-434,57); use=FStar.FunctionalQueue.fst(158,6-158,33)
                 (=
                  (FStar.Seq.Properties.tail
                   uu___245
                   @x0
                   (FStar.Seq.Base.seq_of_list
                    uu___245
                    @x0
                    (FStar.FunctionalQueue.queue_to_list uu___245 @x0 @x1)))
                  (FStar.Seq.Base.seq_of_list uu___245 @x0 (Prims.Cons_@tl @lb4))))
                Unreachable))))
            ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(158,6-162,51)
            (forall ((@x4 Term))
             (! (implies
               (and
                (HasType @x4 (Prims.list uu___245 @x0))
                ;; def=FStar.FunctionalQueue.fst(159,12-159,28); use=FStar.FunctionalQueue.fst(159,12-159,28)
                (=
                 (FStar.Pervasives.Native.fst
                  uu___245
                  uu___245
                  (Prims.list uu___245 @x0)
                  (Prims.list uu___245 @x0)
                  @x1)
                 @x4))
               ;; def=Prims.fst(427,77-427,89); use=FStar.FunctionalQueue.fst(158,6-162,51)
               (and
                (implies
                 ;; def=FStar.FunctionalQueue.fst(159,12-159,20); use=FStar.FunctionalQueue.fst(159,12-159,20)
                 (not
                  ;; def=FStar.FunctionalQueue.fst(159,12-159,20); use=FStar.FunctionalQueue.fst(159,12-159,20)
                  (BoxBool_proj_0 (Prims.uu___is_Cons uu___245 @x0 @x4)))
                 label_3)
                ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(158,6-162,51)
                (forall ((@x5 Term))
                 (! (implies
                   (HasType @x5 @x0)
                   ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(158,6-162,51)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 (Prims.list uu___245 @x0))
                       ;; def=FStar.FunctionalQueue.fst(159,12-159,20); use=FStar.FunctionalQueue.fst(159,12-159,20)
                       (= @x4 (Prims.Cons uu___245 @x0 @x5 @x6)))
                      ;; def=Prims.fst(368,4-368,99); use=FStar.FunctionalQueue.fst(158,6-162,51)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                          ;; def=Prims.fst(368,4-368,99); use=FStar.FunctionalQueue.fst(158,6-162,51)
                          (forall ((@x8 Term))
                           (! (implies
                             ;; def=Prims.fst(368,75-368,81); use=FStar.FunctionalQueue.fst(158,6-162,51)
                             (Valid
                              ;; def=Prims.fst(368,75-368,81); use=FStar.FunctionalQueue.fst(158,6-162,51)
                              (ApplyTT @x2 @x8))
                             ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(158,6-162,51)
                             (Valid
                              ;; def=Prims.fst(368,86-368,89); use=FStar.FunctionalQueue.fst(158,6-162,51)
                              (ApplyTT @x7 @x8)))
                            :weight 0
                            :pattern ((ApplyTT @x7 @x8))
                            :qid @query.8)))
                         ;; def=Prims.fst(355,2-355,39); use=FStar.FunctionalQueue.fst(158,6-162,51)
                         (and
                          (implies
                           ;; def=FStar.FunctionalQueue.fst(159,18-161,10); use=FStar.FunctionalQueue.fst(160,12-161,10)
                           (= @x6 (Prims.Nil uu___245 @x0))
                           ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(161,16-161,28)
                           (forall ((@x8 Term))
                            (! (implies
                              (and
                               (HasType @x8 Prims.unit)
                               ;; def=FStar.List.Tot.Properties.fsti(123,17-123,28); use=FStar.FunctionalQueue.fst(161,16-161,28)
                               (=
                                (FStar.List.Tot.Base.op_At
                                 uu___245
                                 @x0
                                 (FStar.List.Tot.Base.rev
                                  uu___245
                                  @x0
                                  (FStar.Pervasives.Native.snd
                                   uu___245
                                   uu___245
                                   (Prims.list uu___245 @x0)
                                   (Prims.list uu___245 @x0)
                                   @x1))
                                 (Prims.Nil uu___245 @x0))
                                (FStar.List.Tot.Base.rev
                                 uu___245
                                 @x0
                                 (FStar.Pervasives.Native.snd
                                  uu___245
                                  uu___245
                                  (Prims.list uu___245 @x0)
                                  (Prims.list uu___245 @x0)
                                  @x1))))
                              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(161,16-161,28)
                              (Valid
                               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(161,16-161,28)
                               (ApplyTT @x7 @x8)))
                             :qid @query.9)))
                          (implies
                           ;; def=Prims.fst(355,19-355,21); use=FStar.FunctionalQueue.fst(158,6-162,51)
                           (not
                            ;; def=FStar.FunctionalQueue.fst(159,18-159,20); use=FStar.FunctionalQueue.fst(160,12-160,14)
                            (BoxBool_proj_0 (Prims.uu___is_Nil uu___245 @x0 @x6)))
                           ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(158,6-162,51)
                           (forall ((@x8 Term))
                            (! (implies
                              (and
                               (HasType @x8 (Prims.list uu___245 @x0))
                               ;; def=FStar.FunctionalQueue.fst(159,18-162,9); use=FStar.FunctionalQueue.fst(160,12-162,9)
                               (= @x6 @x8))
                              ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(162,15-162,27)
                              (forall ((@x9 Term))
                               (! (implies
                                 (and
                                  (HasType @x9 Prims.unit)
                                  ;; def=FStar.List.Tot.Properties.fsti(135,17-135,47); use=FStar.FunctionalQueue.fst(162,15-162,27)
                                  (=
                                   (FStar.List.Tot.Base.op_At
                                    uu___245
                                    @x0
                                    (Prims.Cons uu___245 @x0 @x5 (Prims.Nil uu___245 @x0))
                                    (FStar.List.Tot.Base.op_At
                                     uu___245
                                     @x0
                                     @x6
                                     (FStar.List.Tot.Base.rev
                                      uu___245
                                      @x0
                                      (FStar.Pervasives.Native.snd
                                       uu___245
                                       uu___245
                                       (Prims.list uu___245 @x0)
                                       (Prims.list uu___245 @x0)
                                       @x1))))
                                   (FStar.List.Tot.Base.op_At
                                    uu___245
                                    @x0
                                    (FStar.List.Tot.Base.op_At
                                     uu___245
                                     @x0
                                     (Prims.Cons uu___245 @x0 @x5 (Prims.Nil uu___245 @x0))
                                     @x6)
                                    (FStar.List.Tot.Base.rev
                                     uu___245
                                     @x0
                                     (FStar.Pervasives.Native.snd
                                      uu___245
                                      uu___245
                                      (Prims.list uu___245 @x0)
                                      (Prims.list uu___245 @x0)
                                      @x1)))))
                                 ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(162,15-162,27)
                                 (Valid
                                  ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(162,15-162,27)
                                  (ApplyTT @x7 @x9)))
                                :qid @query.11)))
                             :qid @query.10)))))
                        :qid @query.7)))
                     :qid @query.6)))
                  :qid @query.5))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FunctionalQueue.lemma_dequeue_ok_list, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___146 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: a) (q: FStar.FunctionalQueue.queue a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Seq.Base.seq_of_list (x :: FStar.FunctionalQueue.queue_to_list q) ==
;         FStar.Seq.Base.cons x (FStar.FunctionalQueue.queue_to_seq q) ==>
;         p pure_result) ==>
;     (forall (b: Prims.list a).
;         FStar.FunctionalQueue.queue_to_list q == b ==>
;         (forall (pure_result: Prims.unit).
;             FStar.Seq.Base.equal (FStar.Seq.Base.seq_of_list ([x] @ b))
;               (FStar.Seq.Base.append (FStar.Seq.Base.seq_of_list [x]) (FStar.Seq.Base.seq_of_list b)
;               ) ==>
;             (forall (pure_result: Prims.unit).
;                 FStar.Seq.Base.seq_of_list (FStar.Seq.Base.seq_to_list (FStar.Seq.Base.create 1 x)) ==
;                 FStar.Seq.Base.create 1 x ==>
;                 p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_cons_list_seq’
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
       (HasType @x0 (Tm_type uu___146))
       (HasType @x1 @x0)
       (HasType @x2 (FStar.FunctionalQueue.queue uu___146 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(166,1-168,37)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.FunctionalQueue.fst(165,12-165,81); use=FStar.FunctionalQueue.fst(166,1-168,37)
              (or
               label_2
               ;; def=FStar.FunctionalQueue.fst(165,12-165,81); use=FStar.FunctionalQueue.fst(166,1-168,37)
               (=
                (FStar.Seq.Base.seq_of_list
                 uu___146
                 @x0
                 (Prims.Cons uu___146 @x0 @x1 (FStar.FunctionalQueue.queue_to_list uu___146 @x0 @x2)))
                (FStar.Seq.Base.cons
                 uu___146
                 @x0
                 @x1
                 (FStar.FunctionalQueue.queue_to_seq uu___146 @x0 @x2)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(166,1-168,37)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(166,1-168,37)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(166,1-168,37)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(166,1-168,37)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(166,1-168,37)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 (Prims.list uu___146 @x0))
             ;; def=FStar.FunctionalQueue.fst(166,6-166,27); use=FStar.FunctionalQueue.fst(166,6-166,27)
             (= (FStar.FunctionalQueue.queue_to_list uu___146 @x0 @x2) @x4))
            ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(167,2-167,31)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 Prims.unit)
                ;; def=FStar.FunctionalQueue.fst(124,21-124,108); use=FStar.FunctionalQueue.fst(167,2-167,31)
                (Valid
                 ;; def=FStar.FunctionalQueue.fst(124,21-124,108); use=FStar.FunctionalQueue.fst(167,2-167,31)
                 (FStar.Seq.Base.equal
                  uu___146
                  @x0
                  (FStar.Seq.Base.seq_of_list
                   uu___146
                   @x0
                   (FStar.List.Tot.Base.append
                    uu___146
                    @x0
                    (Prims.Cons uu___146 @x0 @x1 (Prims.Nil uu___146 @x0))
                    @x4))
                  (FStar.Seq.Base.append
                   uu___146
                   @x0
                   (FStar.Seq.Base.seq_of_list
                    uu___146
                    @x0
                    (Prims.Cons uu___146 @x0 @x1 (Prims.Nil uu___146 @x0)))
                   (FStar.Seq.Base.seq_of_list uu___146 @x0 @x4)))))
               ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(168,2-168,20)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 Prims.unit)
                   ;; def=FStar.Seq.Properties.fsti(438,12-438,46); use=FStar.FunctionalQueue.fst(168,2-168,20)
                   (=
                    (FStar.Seq.Base.seq_of_list
                     uu___146
                     @x0
                     (FStar.Seq.Base.seq_to_list
                      uu___146
                      @x0
                      (FStar.Seq.Base.create uu___146 @x0 (BoxInt 1) @x1)))
                    (FStar.Seq.Base.create uu___146 @x0 (BoxInt 1) @x1)))
                  ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(168,2-168,20)
                  (Valid
                   ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(168,2-168,20)
                   (ApplyTT @x3 @x6)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FunctionalQueue.lemma_cons_list_seq, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___149 () Universe)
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
 (! ;; def=FStar.FunctionalQueue.fsti(68,59-72,22); use=FStar.FunctionalQueue.fsti(68,59-68,64)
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
; Encoding query formula : forall (a: Type)
;   (q: FStar.FunctionalQueue.queue a {FStar.FunctionalQueue.not_empty q})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (b: a & FStar.FunctionalQueue.queue a).
;     FStar.FunctionalQueue.dequeue q == b ==>
;     (forall (b: a) (b: FStar.FunctionalQueue.queue a).
;         b == (b, b) ==>
;         FStar.Seq.Base.length (FStar.FunctionalQueue.queue_to_seq q) > 0 /\
;         (b == FStar.Seq.Properties.head (FStar.FunctionalQueue.queue_to_seq q) ==>
;           FStar.Seq.Base.length (FStar.FunctionalQueue.queue_to_seq q) > 0))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.FunctionalQueue.lemma_dequeue_ok’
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
   ;; def=FStar.FunctionalQueue.fsti(68,0-72,22); use=FStar.FunctionalQueue.fsti(68,0-72,22)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___149))
       (HasType @x1 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 uu___149 @x0))
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fsti(69,2-71,55)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType
           @x3
           (FStar.Pervasives.Native.tuple2
            uu___149
            uu___149
            @x0
            (FStar.FunctionalQueue.queue uu___149 @x0)))
          ;; def=FStar.FunctionalQueue.fsti(69,7-69,25); use=FStar.FunctionalQueue.fsti(69,7-69,25)
          (= (FStar.FunctionalQueue.dequeue uu___149 @x0 @x1) @x3))
         ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fsti(69,2-71,55)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 @x0)
            ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fsti(69,2-71,55)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 (FStar.FunctionalQueue.queue uu___149 @x0))
                ;; def=FStar.FunctionalQueue.fsti(69,7-69,13); use=FStar.FunctionalQueue.fsti(69,7-69,13)
                (=
                 @x3
                 (FStar.Pervasives.Native.Mktuple2
                  uu___149
                  uu___149
                  @x0
                  (FStar.FunctionalQueue.queue uu___149 @x0)
                  @x4
                  @x5)))
               ;; def=FStar.FunctionalQueue.fsti(70,3-71,52); use=FStar.FunctionalQueue.fsti(70,3-71,52)
               (and
                ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.FunctionalQueue.fsti(70,18-70,34)
                (or
                 label_1
                 ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.FunctionalQueue.fsti(70,18-70,34)
                 (>
                  (BoxInt_proj_0
                   (FStar.Seq.Base.length
                    uu___149
                    @x0
                    (FStar.FunctionalQueue.queue_to_seq uu___149 @x0 @x1)))
                  (BoxInt_proj_0 (BoxInt 0))))
                (implies
                 ;; def=FStar.FunctionalQueue.fsti(70,3-70,34); use=FStar.FunctionalQueue.fsti(70,3-70,34)
                 (=
                  @x4
                  (FStar.Seq.Properties.head
                   uu___149
                   @x0
                   (FStar.FunctionalQueue.queue_to_seq uu___149 @x0 @x1)))
                 ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.FunctionalQueue.fsti(71,36-71,52)
                 (or
                  label_2
                  ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.FunctionalQueue.fsti(71,36-71,52)
                  (>
                   (BoxInt_proj_0
                    (FStar.Seq.Base.length
                     uu___149
                     @x0
                     (FStar.FunctionalQueue.queue_to_seq uu___149 @x0 @x1)))
                   (BoxInt_proj_0 (BoxInt 0)))))))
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

; QUERY ID: (FStar.FunctionalQueue.lemma_dequeue_ok, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___149 () Universe)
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
 (! ;; def=FStar.FunctionalQueue.fst(171,4-173,63); use=FStar.FunctionalQueue.fst(174,6-175,63)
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
; Encoding query formula : forall (a: Type) (q: FStar.FunctionalQueue.queue a {FStar.FunctionalQueue.not_empty q}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       forall (b: a & FStar.FunctionalQueue.queue a).
;         FStar.FunctionalQueue.dequeue q == b ==>
;         (forall (b: a) (b: FStar.FunctionalQueue.queue a).
;             b == (b, b) ==>
;             FStar.Seq.Base.length (FStar.FunctionalQueue.queue_to_seq q) > 0 /\
;             (b == FStar.Seq.Properties.head (FStar.FunctionalQueue.queue_to_seq q) ==>
;               FStar.Seq.Base.length (FStar.FunctionalQueue.queue_to_seq q) > 0))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           (let hd, tl = FStar.FunctionalQueue.dequeue q in
;             hd == FStar.Seq.Properties.head (FStar.FunctionalQueue.queue_to_seq q) /\
;             FStar.FunctionalQueue.equal tl
;               (FStar.FunctionalQueue.queue_of_seq (FStar.Seq.Properties.tail (FStar.FunctionalQueue.queue_to_seq
;                           q)))) ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           FStar.Pervasives.Native.fst (FStar.FunctionalQueue.dequeue q) ::
;           FStar.FunctionalQueue.queue_to_list (FStar.Pervasives.Native.snd (FStar.FunctionalQueue.dequeue
;                     q)) ==
;           FStar.FunctionalQueue.queue_to_list q ==>
;           (forall (pure_result: Prims.unit).
;               FStar.Seq.Base.seq_of_list (FStar.Pervasives.Native.fst (FStar.FunctionalQueue.dequeue
;                         q) ::
;                   FStar.FunctionalQueue.queue_to_list (FStar.Pervasives.Native.snd (FStar.FunctionalQueue.dequeue
;                             q))) ==
;               FStar.Seq.Base.cons (FStar.Pervasives.Native.fst (FStar.FunctionalQueue.dequeue q))
;                 (FStar.FunctionalQueue.queue_to_seq (FStar.Pervasives.Native.snd (FStar.FunctionalQueue.dequeue
;                             q))) ==>
;               p pure_result)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_dequeue_ok’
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
      (and
       (HasType @x0 (Tm_type uu___149))
       (HasType @x1 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 uu___149 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.FunctionalQueue.fst(174,6-175,63); use=FStar.FunctionalQueue.fst(174,6-175,63)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(174,6-175,63)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType
               @x3
               (FStar.Pervasives.Native.tuple2
                uu___149
                uu___149
                @x0
                (FStar.FunctionalQueue.queue uu___149 @x0)))
              ;; def=FStar.FunctionalQueue.fst(171,15-171,33); use=FStar.FunctionalQueue.fst(174,6-175,63)
              (= (FStar.FunctionalQueue.dequeue uu___149 @x0 @x1) @x3))
             ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(174,6-175,63)
             (forall ((@x4 Term))
              (! (implies
                (HasType @x4 @x0)
                ;; def=Prims.fst(381,28-381,49); use=FStar.FunctionalQueue.fst(174,6-175,63)
                (forall ((@x5 Term))
                 (! (implies
                   (and
                    (HasType @x5 (FStar.FunctionalQueue.queue uu___149 @x0))
                    ;; def=FStar.FunctionalQueue.fst(171,15-171,21); use=FStar.FunctionalQueue.fst(174,6-175,63)
                    (=
                     @x3
                     (FStar.Pervasives.Native.Mktuple2
                      uu___149
                      uu___149
                      @x0
                      (FStar.FunctionalQueue.queue uu___149 @x0)
                      @x4
                      @x5)))
                   ;; def=FStar.FunctionalQueue.fst(172,11-173,60); use=FStar.FunctionalQueue.fst(174,6-175,63)
                   (and
                    ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.FunctionalQueue.fst(172,26-172,42)
                    (or
                     label_1
                     ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.FunctionalQueue.fst(174,6-175,63)
                     (>
                      (BoxInt_proj_0
                       (FStar.Seq.Base.length
                        uu___149
                        @x0
                        (FStar.FunctionalQueue.queue_to_seq uu___149 @x0 @x1)))
                      (BoxInt_proj_0 (BoxInt 0))))
                    (implies
                     ;; def=FStar.FunctionalQueue.fst(172,11-172,42); use=FStar.FunctionalQueue.fst(174,6-175,63)
                     (=
                      @x4
                      (FStar.Seq.Properties.head
                       uu___149
                       @x0
                       (FStar.FunctionalQueue.queue_to_seq uu___149 @x0 @x1)))
                     ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.FunctionalQueue.fst(173,44-173,60)
                     (or
                      label_2
                      ;; def=FStar.Seq.Properties.fsti(42,28-42,40); use=FStar.FunctionalQueue.fst(174,6-175,63)
                      (>
                       (BoxInt_proj_0
                        (FStar.Seq.Base.length
                         uu___149
                         @x0
                         (FStar.FunctionalQueue.queue_to_seq uu___149 @x0 @x1)))
                       (BoxInt_proj_0 (BoxInt 0)))))))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(174,6-175,63)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_3 (HasType @x3 Prims.unit))
               (let ((@lb4 (FStar.FunctionalQueue.dequeue uu___149 @x0 @x1)))
                ;; def=FStar.FunctionalQueue.fst(172,11-173,62); use=FStar.FunctionalQueue.fst(174,6-175,63)
                (and
                 ;; def=FStar.FunctionalQueue.fst(172,11-172,42); use=FStar.FunctionalQueue.fst(174,6-175,63)
                 (or
                  label_4
                  ;; def=FStar.FunctionalQueue.fst(172,11-172,42); use=FStar.FunctionalQueue.fst(174,6-175,63)
                  (=
                   (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)
                   (FStar.Seq.Properties.head
                    uu___149
                    @x0
                    (FStar.FunctionalQueue.queue_to_seq uu___149 @x0 @x1))))
                 ;; def=FStar.FunctionalQueue.fst(173,11-173,62); use=FStar.FunctionalQueue.fst(174,6-175,63)
                 (or
                  label_5
                  ;; def=FStar.FunctionalQueue.fst(173,11-173,62); use=FStar.FunctionalQueue.fst(174,6-175,63)
                  (Valid
                   ;; def=FStar.FunctionalQueue.fst(173,11-173,62); use=FStar.FunctionalQueue.fst(174,6-175,63)
                   (FStar.FunctionalQueue.equal
                    uu___149
                    @x0
                    (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)
                    (FStar.FunctionalQueue.queue_of_seq
                     uu___149
                     @x0
                     (FStar.Seq.Properties.tail
                      uu___149
                      @x0
                      (FStar.FunctionalQueue.queue_to_seq uu___149 @x0 @x1)))))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(174,6-175,63)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(174,6-175,63)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(174,6-175,63)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(174,6-175,63)
                (ApplyTT @x2 @x3)))
             :qid @query.6)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(174,6-174,27)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.FunctionalQueue.fst(157,12-157,83); use=FStar.FunctionalQueue.fst(174,6-174,27)
              (=
               (Prims.Cons
                uu___149
                @x0
                (FStar.Pervasives.Native.fst
                 uu___149
                 uu___149
                 @x0
                 (FStar.FunctionalQueue.queue uu___149 @x0)
                 (FStar.FunctionalQueue.dequeue uu___149 @x0 @x1))
                (FStar.FunctionalQueue.queue_to_list
                 uu___149
                 @x0
                 (FStar.Pervasives.Native.snd
                  uu___149
                  uu___149
                  @x0
                  (FStar.FunctionalQueue.queue uu___149 @x0)
                  (FStar.FunctionalQueue.dequeue uu___149 @x0 @x1))))
               (FStar.FunctionalQueue.queue_to_list uu___149 @x0 @x1)))
             ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(175,8-175,27)
             (forall ((@x4 Term))
              (! (implies
                (and
                 (HasType @x4 Prims.unit)
                 ;; def=FStar.FunctionalQueue.fst(165,12-165,81); use=FStar.FunctionalQueue.fst(175,8-175,27)
                 (=
                  (FStar.Seq.Base.seq_of_list
                   uu___149
                   @x0
                   (Prims.Cons
                    uu___149
                    @x0
                    (FStar.Pervasives.Native.fst
                     uu___149
                     uu___149
                     @x0
                     (FStar.FunctionalQueue.queue uu___149 @x0)
                     (FStar.FunctionalQueue.dequeue uu___149 @x0 @x1))
                    (FStar.FunctionalQueue.queue_to_list
                     uu___149
                     @x0
                     (FStar.Pervasives.Native.snd
                      uu___149
                      uu___149
                      @x0
                      (FStar.FunctionalQueue.queue uu___149 @x0)
                      (FStar.FunctionalQueue.dequeue uu___149 @x0 @x1)))))
                  (FStar.Seq.Base.cons
                   uu___149
                   @x0
                   (FStar.Pervasives.Native.fst
                    uu___149
                    uu___149
                    @x0
                    (FStar.FunctionalQueue.queue uu___149 @x0)
                    (FStar.FunctionalQueue.dequeue uu___149 @x0 @x1))
                   (FStar.FunctionalQueue.queue_to_seq
                    uu___149
                    @x0
                    (FStar.Pervasives.Native.snd
                     uu___149
                     uu___149
                     @x0
                     (FStar.FunctionalQueue.queue uu___149 @x0)
                     (FStar.FunctionalQueue.dequeue uu___149 @x0 @x1))))))
                ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(175,8-175,27)
                (Valid
                 ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(175,8-175,27)
                 (ApplyTT @x2 @x4)))
               :qid @query.8)))
            :qid @query.7)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FunctionalQueue.lemma_dequeue_ok, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___73 () Universe)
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
 (! ;; def=FStar.FunctionalQueue.fsti(74,56-76,19); use=FStar.FunctionalQueue.fsti(74,56-74,61)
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
; Encoding query formula : forall (a: Type)
;   (q: FStar.FunctionalQueue.queue a {FStar.FunctionalQueue.not_empty q})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   FStar.Seq.Base.length (FStar.FunctionalQueue.queue_to_seq q) > 0
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.FunctionalQueue.lemma_peek_ok’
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
   ;; def=FStar.FunctionalQueue.fsti(74,0-76,19); use=FStar.FunctionalQueue.fsti(74,0-76,19)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___73))
       (HasType @x1 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 uu___73 @x0))
       (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.FunctionalQueue.fsti(75,22-75,38)
      (or
       label_1
       ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.FunctionalQueue.fsti(75,22-75,38)
       (>
        (BoxInt_proj_0
         (FStar.Seq.Base.length uu___73 @x0 (FStar.FunctionalQueue.queue_to_seq uu___73 @x0 @x1)))
        (BoxInt_proj_0 (BoxInt 0)))))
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

; QUERY ID: (FStar.FunctionalQueue.lemma_peek_ok, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.FunctionalQueue.peek (Universe Term Term) Term)
; Equation for FStar.FunctionalQueue.peek
;;; Fact-ids: Name FStar.FunctionalQueue.peek; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(105,4-105,8); use=FStar.FunctionalQueue.fst(105,4-105,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.FunctionalQueue.peek @u0 @x1 @x2)
     (FStar.List.Tot.Base.hd
      @u0
      @x1
      (FStar.Pervasives.Native.fst @u0 @u0 (Prims.list @u0 @x1) (Prims.list @u0 @x1) @x2)))
    :pattern ((FStar.FunctionalQueue.peek @u0 @x1 @x2))
    :qid equation_FStar.FunctionalQueue.peek))
  :named equation_FStar.FunctionalQueue.peek))
; Lemma: FStar.FunctionalQueue.lemma_dequeue_ok
;;; Fact-ids: Name FStar.FunctionalQueue.lemma_dequeue_ok; Namespace FStar.FunctionalQueue
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1)))
     (let ((@lb3 (FStar.FunctionalQueue.dequeue @u0 @x1 @x2)))
      ;; def=FStar.FunctionalQueue.fsti(70,3-71,54); use=FStar.FunctionalQueue.fst(170,4-170,20)
      (and
       ;; def=FStar.FunctionalQueue.fsti(70,3-70,34); use=FStar.FunctionalQueue.fst(170,4-170,20)
       (=
        (FStar.Pervasives.Native.Mktuple2_@_1 @lb3)
        (FStar.Seq.Properties.head @u0 @x1 (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2)))
       ;; def=FStar.FunctionalQueue.fsti(71,3-71,54); use=FStar.FunctionalQueue.fst(170,4-170,20)
       (Valid
        ;; def=FStar.FunctionalQueue.fsti(71,3-71,54); use=FStar.FunctionalQueue.fst(170,4-170,20)
        (FStar.FunctionalQueue.equal
         @u0
         @x1
         (FStar.Pervasives.Native.Mktuple2_@_2 @lb3)
         (FStar.FunctionalQueue.queue_of_seq
          @u0
          @x1
          (FStar.Seq.Properties.tail @u0 @x1 (FStar.FunctionalQueue.queue_to_seq @u0 @x1 @x2))))))))
    :pattern ((FStar.FunctionalQueue.dequeue @u0 @x1 @x2))
    :qid lemma_FStar.FunctionalQueue.lemma_dequeue_ok))
  :named lemma_FStar.FunctionalQueue.lemma_dequeue_ok))
; free var typing
;;; Fact-ids: Name FStar.FunctionalQueue.peek; Namespace FStar.FunctionalQueue
(assert
 (! ;; def=FStar.FunctionalQueue.fst(105,4-105,8); use=FStar.FunctionalQueue.fst(105,4-105,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 @u0 @x1)))
     (HasType (FStar.FunctionalQueue.peek @u0 @x1 @x2) @x1))
    :pattern ((FStar.FunctionalQueue.peek @u0 @x1 @x2))
    :qid typing_FStar.FunctionalQueue.peek))
  :named typing_FStar.FunctionalQueue.peek))
(push) ;; push{1
; universe local constant
(declare-fun uu___73 () Universe)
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
 (! ;; def=FStar.FunctionalQueue.fst(178,6-178,49); use=FStar.FunctionalQueue.fst(179,6-179,29)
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
; Encoding query formula : forall (a: Type) (q: FStar.FunctionalQueue.queue a {FStar.FunctionalQueue.not_empty q}).
;   (forall (_: Prims.squash Prims.l_True).
;       (* - Could not prove post-condition *)
;       FStar.Seq.Base.length (FStar.FunctionalQueue.queue_to_seq q) > 0) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       (forall (pure_result: Prims.unit).
;           FStar.FunctionalQueue.peek q ==
;           FStar.Seq.Properties.head (FStar.FunctionalQueue.queue_to_seq q) ==>
;           p pure_result) ==>
;       (forall (pure_result: Prims.unit).
;           FStar.Pervasives.Native.fst (FStar.FunctionalQueue.dequeue q) ::
;           FStar.FunctionalQueue.queue_to_list (FStar.Pervasives.Native.snd (FStar.FunctionalQueue.dequeue
;                     q)) ==
;           FStar.FunctionalQueue.queue_to_list q ==>
;           p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let lemma_peek_ok’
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
      (and
       (HasType @x0 (Tm_type uu___73))
       (HasType @x1 (Tm_refine_7064271eb7f3fc9b65cf14c682686963 uu___73 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.FunctionalQueue.fst(179,6-179,29); use=FStar.FunctionalQueue.fst(179,6-179,29)
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
          ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.FunctionalQueue.fst(178,32-178,48)
          (or
           label_1
           ;; def=FStar.Seq.Properties.fsti(40,28-40,40); use=FStar.FunctionalQueue.fst(179,6-179,29)
           (>
            (BoxInt_proj_0
             (FStar.Seq.Base.length uu___73 @x0 (FStar.FunctionalQueue.queue_to_seq uu___73 @x0 @x1)))
            (BoxInt_proj_0 (BoxInt 0)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 (Prims.pure_post U_zero Prims.unit))
           ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(179,6-179,29)
           (forall ((@x3 Term))
            (! (implies
              (and
               (or label_2 (HasType @x3 Prims.unit))
               ;; def=FStar.FunctionalQueue.fst(178,12-178,49); use=FStar.FunctionalQueue.fst(179,6-179,29)
               (or
                label_3
                ;; def=FStar.FunctionalQueue.fst(178,12-178,49); use=FStar.FunctionalQueue.fst(179,6-179,29)
                (=
                 (FStar.FunctionalQueue.peek uu___73 @x0 @x1)
                 (FStar.Seq.Properties.head
                  uu___73
                  @x0
                  (FStar.FunctionalQueue.queue_to_seq uu___73 @x0 @x1)))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(179,6-179,29)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(179,6-179,29)
               (ApplyTT @x2 @x3)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(179,6-179,29)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(179,6-179,29)
                (ApplyTT @x2 @x3)))
             :qid @query.3)))
          ;; def=Prims.fst(409,36-409,97); use=FStar.FunctionalQueue.fst(179,6-179,29)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 Prims.unit)
              ;; def=FStar.FunctionalQueue.fst(157,12-157,83); use=FStar.FunctionalQueue.fst(179,6-179,27)
              (=
               (Prims.Cons
                uu___73
                @x0
                (FStar.Pervasives.Native.fst
                 uu___73
                 uu___73
                 @x0
                 (FStar.FunctionalQueue.queue uu___73 @x0)
                 (FStar.FunctionalQueue.dequeue uu___73 @x0 @x1))
                (FStar.FunctionalQueue.queue_to_list
                 uu___73
                 @x0
                 (FStar.Pervasives.Native.snd
                  uu___73
                  uu___73
                  @x0
                  (FStar.FunctionalQueue.queue uu___73 @x0)
                  (FStar.FunctionalQueue.dequeue uu___73 @x0 @x1))))
               (FStar.FunctionalQueue.queue_to_list uu___73 @x0 @x1)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(179,6-179,29)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.FunctionalQueue.fst(179,6-179,29)
              (ApplyTT @x2 @x3)))
            :qid @query.4)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.FunctionalQueue.lemma_peek_ok, 2)
; STATUS: unsat
