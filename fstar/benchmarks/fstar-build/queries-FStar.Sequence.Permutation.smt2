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

(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Sequence.Base.all_seq_facts (Universe) Term)
(declare-fun FStar.Sequence.Base.append (Universe Term Term Term) Term)
(declare-fun FStar.Sequence.Base.append@tok (Universe) Term)
(declare-fun FStar.Sequence.Base.append_sums_lengths_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.append_take_drop_ranks_less_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.append_then_take_or_drop_fact (Universe Term) Term)
(declare-fun FStar.Sequence.Base.build (Universe Term Term Term) Term)
(declare-fun FStar.Sequence.Base.build@tok (Universe) Term)
(declare-fun FStar.Sequence.Base.build_contains_equiv_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.build_increments_length_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.contains (Universe Term Term Term) Term)
(declare-fun FStar.Sequence.Base.contains_iff_exists_index_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.drop (Universe Term Term Term) Term)
(declare-fun FStar.Sequence.Base.drop_commutes_with_build_fact (Universe Term) Term)
(declare-fun FStar.Sequence.Base.drop_commutes_with_in_range_update_fact (Universe Term) Term)
(declare-fun FStar.Sequence.Base.drop_contains_equiv_exists_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.drop_ignores_out_of_range_update_fact (Universe Term) Term)
(declare-fun FStar.Sequence.Base.drop_index_offset_fact (Universe Term) Term)
(declare-fun FStar.Sequence.Base.drop_length_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.drop_ranks_less_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.drop_then_drop_fact (Universe Term) Term)
(declare-fun FStar.Sequence.Base.drop_zero_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.element_ranks_less_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.empty (Universe Term) Term)
(declare-fun FStar.Sequence.Base.empty_doesnt_contain_anything_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.equal (Universe Term Term Term) Term)
(declare-fun FStar.Sequence.Base.equal@tok (Universe) Term)
(declare-fun FStar.Sequence.Base.equal_def_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.extensionality_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.index (Universe Term Term Term) Term)
(declare-fun FStar.Sequence.Base.index@tok (Universe) Term)
(declare-fun FStar.Sequence.Base.index_after_append_fact (Universe Term) Term)
(declare-fun FStar.Sequence.Base.index_into_build_fact (Universe Term) Term)
(declare-fun FStar.Sequence.Base.index_into_drop_fact (Universe Term) Term)
(declare-fun FStar.Sequence.Base.index_into_singleton_fact (Universe Term) Term)
(declare-fun FStar.Sequence.Base.index_into_take_fact (Universe Term) Term)
(declare-fun FStar.Sequence.Base.is_prefix (Universe Term Term Term) Term)
(declare-fun FStar.Sequence.Base.is_prefix@tok (Universe) Term)
(declare-fun FStar.Sequence.Base.is_prefix_def_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.length (Universe Term Term) Term)
(declare-fun FStar.Sequence.Base.length_of_empty_is_zero_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.length_zero_implies_empty_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.rank (Universe Term Term) Term)
(declare-fun FStar.Sequence.Base.rank_def_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.seq (Universe Term) Term)
(declare-fun FStar.Sequence.Base.singleton (Universe Term Term) Term)
(declare-fun FStar.Sequence.Base.singleton_length_one_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.take (Universe Term Term Term) Term)
(declare-fun FStar.Sequence.Base.take_commutes_with_in_range_update_fact (Universe Term) Term)
(declare-fun FStar.Sequence.Base.take_contains_equiv_exists_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.take_ignores_out_of_range_update_fact (Universe Term) Term)
(declare-fun FStar.Sequence.Base.take_length_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.take_ranks_less_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.take_zero_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.update (Universe Term Term Term Term) Term)
(declare-fun FStar.Sequence.Base.update_maintains_length_fact (Universe) Term)
(declare-fun FStar.Sequence.Base.update_then_index_fact (Universe) Term)
(declare-fun FStar.Sequence.Permutation.index_fun (Universe Term Term) Term)
(declare-fun FStar.Sequence.Permutation.nat_at_most (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_False () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_iff (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.l_not (Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.op_disEquality (Term Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_0547a0b7a41ddd08a4dee7e0e4528800 (Universe Term Term Term) Term)
(declare-fun Tm_abs_0567540a498d367dd4c82d903ec71019 (Universe Term) Term)
(declare-fun Tm_abs_05b275bd502bbe5a76125f9dc399ddf3 (Universe Term) Term)
(declare-fun Tm_abs_0f68edc689110ec65757bb37ca205f73 (Universe Term) Term)
(declare-fun Tm_abs_1151c47a1d95c0c6ca34be1d50a8d6e0 (Universe Term) Term)
(declare-fun Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8 (Universe) Term)
(declare-fun Tm_abs_128e49cd4bfc24f44b1663478d182ce6 (Term Universe Term Term) Term)
(declare-fun Tm_abs_163806e326ca2b51f157df11d49a36da (Universe Term Term) Term)
(declare-fun Tm_abs_19ec8aaff27090d9e0464fd74e6464d0 (Universe) Term)
(declare-fun Tm_abs_1ada9c02d256ad954b52b91efd105150 (Universe) Term)
(declare-fun Tm_abs_1bf2820421acd7ed210c109892ba34d9 (Universe Term Term) Term)
(declare-fun Tm_abs_1c5479f9bcf19a8dcfe9bee1b9ee17fb (Universe Term) Term)
(declare-fun Tm_abs_1f2dda945a978075dcf33fe073bd9975 (Universe Term) Term)
(declare-fun Tm_abs_22069a172c56fc0ceb788d820e7b177e (Universe) Term)
(declare-fun Tm_abs_226980d47f02bb277fa3a3454c1e0d86 (Universe) Term)
(declare-fun Tm_abs_23022bb4b3afe68f0d0ef55ef7d16e5c (Universe Term Term Term) Term)
(declare-fun Tm_abs_25eae9a1fe222cc6d05eb9258c224c9a (Term Universe Term Term) Term)
(declare-fun Tm_abs_2ef6e4784b6dcb645a47e378db89730c (Term Universe Term Term) Term)
(declare-fun Tm_abs_302d626478169f0b02fc58261f2406b3 (Universe) Term)
(declare-fun Tm_abs_32496a3b09f953599fe1c9eea11881e1 (Universe Term Term) Term)
(declare-fun Tm_abs_32fd72341335f10c0ef8c0af529a105b (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_35539c5642d9f42cc134fab540dd470b (Term Universe Term Term) Term)
(declare-fun Tm_abs_35b18bb466d94cee8611661b19248d4a (Universe Term Term Term) Term)
(declare-fun Tm_abs_37206327e5cf6912d430e1af86a052b1 (Term Universe Term) Term)
(declare-fun Tm_abs_3742d8b903757a0a84a57d79ddbd78fe (Universe Term Term) Term)
(declare-fun Tm_abs_38047181deb5d94353d248ded165b7c7 (Term Universe Term Term) Term)
(declare-fun Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a (Universe) Term)
(declare-fun Tm_abs_3d6c4ade4f10fee97b2484384d37b647 (Universe Term) Term)
(declare-fun Tm_abs_3f61847578758d35759ddb879673a3ba (Universe) Term)
(declare-fun Tm_abs_3fa0ad8b26c83a3c13c48a1994dd3194 (Universe Term) Term)
(declare-fun Tm_abs_431f1bb3b516852ea68e0e6ab7eee31e (Universe Term Term) Term)
(declare-fun Tm_abs_43f22e9132fb58a8711b38c8198c2c68 (Term Universe) Term)
(declare-fun Tm_abs_44b226c12a2b48ec18f1faf0c8b4ab99 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_45500d2682a3310c264f56d5dacb9b43 (Term Universe Term) Term)
(declare-fun Tm_abs_46c2f10008cabfdc19a17a45d77ae776 (Universe Term) Term)
(declare-fun Tm_abs_48397b3a28299541507a2be40c84d3d1 (Universe Term Term) Term)
(declare-fun Tm_abs_4868be7d593c50694a0c86cba212f1e0 (Universe) Term)
(declare-fun Tm_abs_4b38e8771f80643b2dc6e12f74a1057c (Universe Term) Term)
(declare-fun Tm_abs_4e1d22fbb8c9897184de820b62c02550 (Term Universe Term Term) Term)
(declare-fun Tm_abs_4e7dedf32184306271715862156c3c04 (Universe) Term)
(declare-fun Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58 (Universe) Term)
(declare-fun Tm_abs_50fe357bd8893ddee0c8a682b5d7d3b6 (Universe Term) Term)
(declare-fun Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd (Universe) Term)
(declare-fun Tm_abs_529cc047b7fe0d013db7fc528d950c3a (Term Universe Term Term) Term)
(declare-fun Tm_abs_530758dbb0ba1d484373525421a7f98a (Universe Term) Term)
(declare-fun Tm_abs_556ab7ab1e52a957c45672d87ed311e8 (Universe) Term)
(declare-fun Tm_abs_5ab85dc9a0f1d91e16b4edecb270a19e (Universe Term) Term)
(declare-fun Tm_abs_5b0af2a1c600c23397bd9d829ce73620 (Universe Term) Term)
(declare-fun Tm_abs_5e78151d7301297d71545b00b99d1755 (Universe Term Term) Term)
(declare-fun Tm_abs_5f54611748f16fa67cb919aa85e273bb (Universe) Term)
(declare-fun Tm_abs_60a5e4ff4d5b4a5d7fe79d2e2974c1f0 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_6165a8c8ae37ad9a45154b0fd0623966 (Term Universe Term Term) Term)
(declare-fun Tm_abs_6321ebe28421a66eb05066f6944ded6c (Universe Term Term) Term)
(declare-fun Tm_abs_64aa22b2c983112b763b0cb478d22dd3 (Universe) Term)
(declare-fun Tm_abs_65b424fe635f03728a0a355c8501d87e (Universe) Term)
(declare-fun Tm_abs_66bbee83506544a8138fef5619f415b9 (Universe) Term)
(declare-fun Tm_abs_6c48df9c39f9a0742957bb80259acd6b (Universe) Term)
(declare-fun Tm_abs_6da5fcb3535a6ceba4e0a7f3074522bb (Universe Term) Term)
(declare-fun Tm_abs_70280b6c57e696921cb5cfdce2479e09 (Universe) Term)
(declare-fun Tm_abs_74cf89a5d1d287cea6f264d7eb30944a (Universe) Term)
(declare-fun Tm_abs_77e3f799c45ca981ff495ec46bfdabc8 (Universe Term Term) Term)
(declare-fun Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037 (Universe) Term)
(declare-fun Tm_abs_7ab6fce5c4b735583e2db5ac4372cb18 (Term Universe Term Term) Term)
(declare-fun Tm_abs_7d7c2308853335e5f6a27bb57b44091c (Universe Term) Term)
(declare-fun Tm_abs_7e05f2d5a5129f3c06c43e09003184b9 (Universe Term) Term)
(declare-fun Tm_abs_7fa1a79b8eccc2c1d7b124b4bc05c797 (Universe Term) Term)
(declare-fun Tm_abs_8440569061514a0025d171368b61c6a7 (Universe Term) Term)
(declare-fun Tm_abs_86473cec78b2ecfc16387058cf9f8d0e (Universe) Term)
(declare-fun Tm_abs_8656d0aba98f76ebb9ef7d8a5d647368 (Universe Term) Term)
(declare-fun Tm_abs_8794469bccccb773071734484935a62f (Universe Term) Term)
(declare-fun Tm_abs_89bea7ef285f273994c80cbba3bda413 (Universe) Term)
(declare-fun Tm_abs_8ab219905b6c2f98afdea0d8a2581dda (Universe Term Term) Term)
(declare-fun Tm_abs_8bc5af8684eff111cd1ad6357c930d7f (Term Universe Term Term) Term)
(declare-fun Tm_abs_8d358181fb543677b26f55a7904e4031 (Universe) Term)
(declare-fun Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_940318dac7c9fbeb9235d3c706dcc951 (Universe Term) Term)
(declare-fun Tm_abs_95ad888ae7effdf97daaf92bebe22cb9 (Universe) Term)
(declare-fun Tm_abs_95c6a6821f6329719244f46e2ba9aa8a (Term Universe Term) Term)
(declare-fun Tm_abs_96792c5777f7fa46c8f5fca86cb30c51 (Term Universe Term Term) Term)
(declare-fun Tm_abs_9965cdfdd50a12cba25658da3720da53 (Universe Term Term) Term)
(declare-fun Tm_abs_9972f1508e792e8287662a25b07152b3 (Universe Term) Term)
(declare-fun Tm_abs_9adfac6f43f92f35f2e1270e8c846999 (Term Universe Term Term) Term)
(declare-fun Tm_abs_9d94edcb77915b61ad1f5d7b495a65d3 (Universe Term) Term)
(declare-fun Tm_abs_9ead8e6cde55e30081a5ecd79dade35b (Universe) Term)
(declare-fun Tm_abs_9f5c2f6307be795fceb49c4d3977cca5 (Universe) Term)
(declare-fun Tm_abs_a2956f6222d1cd552e85c7df67ba2e4b (Universe Term Term) Term)
(declare-fun Tm_abs_a29c14cc8769b5fc8264273c81750697 (Universe) Term)
(declare-fun Tm_abs_a33febf114cfaf3ad847528c12555a33 (Term Universe Term Term) Term)
(declare-fun Tm_abs_a5a5595c8a20ba0bc0036f82e0d5ba1b (Universe Term Term) Term)
(declare-fun Tm_abs_a5e642002be72df1dc34d516e38cf44c (Universe Term) Term)
(declare-fun Tm_abs_a6dcd6e059edf66d2111e3d4d17f0b56 (Universe Term Term) Term)
(declare-fun Tm_abs_a710644814e219739b2e48a7dc52af1c (Universe Term Term) Term)
(declare-fun Tm_abs_a7151e66227271dd8bafe834a04e48a3 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_a8f2386133b8a4d267ad299f11e2eff1 (Universe Term Term) Term)
(declare-fun Tm_abs_ad23239788dfa9c2d0ac96e4055e5ebb (Universe Term Term) Term)
(declare-fun Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4 (Universe Term Term Term) Term)
(declare-fun Tm_abs_aff2503f3f1830a0fe74775c7c9762e9 (Universe Term Term) Term)
(declare-fun Tm_abs_b365421ac8f75adba6fb2bdaadd991c0 (Term Universe) Term)
(declare-fun Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c (Universe) Term)
(declare-fun Tm_abs_b6ad043746e3284562da8f78a0dabfe2 (Universe Term) Term)
(declare-fun Tm_abs_b98ffc521d5e3891c5620ece7724af20 (Universe Term Term) Term)
(declare-fun Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee (Universe) Term)
(declare-fun Tm_abs_bb55345ae9f4b3b6d8e1d2899ea4a492 (Universe Term) Term)
(declare-fun Tm_abs_bd076f603bdbc752dd7141c3c98628d6 (Universe) Term)
(declare-fun Tm_abs_bd4c70377a2e59797e271c793ecd7b5f (Universe Term) Term)
(declare-fun Tm_abs_c0cba7049519767a6ec86ec02f484121 (Term Universe) Term)
(declare-fun Tm_abs_c114f2f2f32cfb6201d399c955a2f6fe (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_c1e53a2c41a859287b57cbda24e18e37 (Universe) Term)
(declare-fun Tm_abs_c217b8f10ad798870898534d567c4f97 (Universe Term Term) Term)
(declare-fun Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_c84e5cc8abb5d1d4e77c86591dfe8a4c (Universe Term Term Term) Term)
(declare-fun Tm_abs_cd0a6c034c477e0204c9914ff3e2142e (Universe Term Term) Term)
(declare-fun Tm_abs_d0f10085d08445dbfe5ffedb31b98f42 (Universe) Term)
(declare-fun Tm_abs_d22878a91510741da92072afcad2619b (Universe Term) Term)
(declare-fun Tm_abs_d498c597f803acdee7a21fc346f300cf (Universe Term Term Term) Term)
(declare-fun Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea (Universe) Term)
(declare-fun Tm_abs_d73f1cd6462221ff682dd00327afd6b2 (Universe Term Term Term) Term)
(declare-fun Tm_abs_d92f5ae918ff8257c4ef99a370103dd6 (Universe) Term)
(declare-fun Tm_abs_dafdd1e772dbd3045ee9b2be1b5978d1 (Universe Term) Term)
(declare-fun Tm_abs_de12274bef9bca92fc298854919d6033 (Universe Term) Term)
(declare-fun Tm_abs_de8bc80a281335391bd3fab6d1ea8fa2 (Universe Term Term) Term)
(declare-fun Tm_abs_e11cb38afa46b88ced180231820f25f0 (Term Universe Term) Term)
(declare-fun Tm_abs_e396a48c039bce289ea22703129920ea (Universe Term) Term)
(declare-fun Tm_abs_e67749f29f6687f5dd07bc5e74b5fffe (Universe Term Term) Term)
(declare-fun Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d (Universe Term Term Term) Term)
(declare-fun Tm_abs_ec0a291bfe14c019921de1fd4fe0cb8d (Term Universe Term) Term)
(declare-fun Tm_abs_f44affb4b17b0be7dc6eba354f798d4c (Universe) Term)
(declare-fun Tm_abs_fa388bd14d1f37066c80a0239ba94b12 (Universe) Term)
(declare-fun Tm_abs_faebc5593fb1c46f4d9612d8ea592369 (Universe Term Term) Term)
(declare-fun Tm_abs_fdfdaa4d1129c117bdc941c29a8ffcf1 (Term Universe) Term)
(declare-fun Tm_abs_fe6e2d90dbe9654ec9c9320dcd50c702 (Universe Term Term) Term)
(declare-fun Tm_abs_ff275cefdc7be6ac33ed76e6f974d79a (Universe Term Term) Term)
; n: Prims.nat{n <= length s} -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_02fee3dbfef7fc557baf388528a92704 (Universe Term Term) Term)
; _: seq ty -> _: seq ty -> Prims.prop
(declare-fun Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2 (Universe) Term)
; i: Prims.nat -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 () Term)
; _: Type -> Prims.GTot prop
(declare-fun Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a (Universe) Term)
; i: Prims.nat{i < length s} -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_78db7a73878259478f25351c0588909c (Universe Term Term) Term)
; s: seq ty -> i: Prims.nat{i < length s} -> ty
(declare-fun Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb (Universe) Term)
; _: seq ty -> _: seq ty -> seq ty
(declare-fun Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3 (Universe) Term)
; _: seq ty -> _: ty -> seq ty
(declare-fun Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3 (Universe) Term)
; n: Prims.nat{n < length (append s0 s1)} -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_a9d31fb8fc716299b4b825461ca17355 (Universe Term Term Term) Term)
; n: Prims.nat{n < length (update s i v)} -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_af8958e51b2f2b506113cd526fbdb451 (Universe Term Term Term Term) Term)
; i: Prims.nat{i < length (build s v)} -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_b9f150a8197c4d7cba8da04e80ae965a (Universe Term Term Term) Term)
; _: FStar.Sequence.Permutation.nat_at_most (S.length s)   -> FStar.Sequence.Permutation.nat_at_most (S.length s)
(declare-fun Tm_arrow_debc1828a95e5cf0c41bbd9af33389c1 (Universe Term Term) Term)
; s: seq ty -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_e5823aae16550686cee617452906b4b6 (Universe Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
; j: i: Prims.int{i >= 0 /\ i < length s1 /\ (i >= 0) /\ (i < length s0)} -> Prims.GTot Prims.prop
(declare-fun Tm_arrow_f5160ef1b10f61eb63515552a3aaf88c (Universe Term Term Term) Term)
(declare-fun Tm_refine_05f23a34de0c19792bb8d663201af6cc (Universe Term Term) Term)
(declare-fun Tm_refine_221b0a3a230a2592e694ffc5985b3be4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_338a0a8d84a4ff0eaabaf3609619fd6a (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_44803f3b37dc634b6eec2723c239d737 (Universe) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_7ff6b523b1cbb229223bd81cf1303a87 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_98660dd1aa886eb2cb14918c16c48dc7 (Universe) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a469932a9415ae1262add82d475afe2e (Universe Term Term Term) Term)
(declare-fun Tm_refine_ab942e165deda51058c658372e5bc9fd (Universe Term Term Term) Term)
(declare-fun Tm_refine_c1424615841f28cac7fc34e92b7ff33c (Term) Term)
(declare-fun Tm_refine_cbf770e524ca53b6017e68641a1ba216 (Universe Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.Sequence.Base.op_Dollar_Plus; Namespace FStar.Sequence.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Sequence.Base.append @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.append@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.Sequence.Base.append @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_0912680a370c1f62bad0e2faaf73dae8))
  :named @kick_partial_app_0912680a370c1f62bad0e2faaf73dae8))
; kick_partial_app
;;; Fact-ids: Name FStar.Sequence.Base.op_Dollar_Colon_Colon; Namespace FStar.Sequence.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Sequence.Base.build @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.build@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.Sequence.Base.build @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_7b1649a40bb7e023fbb4c745119664c2))
  :named @kick_partial_app_7b1649a40bb7e023fbb4c745119664c2))
; kick_partial_app
;;; Fact-ids: Name FStar.Sequence.Base.op_Dollar_Equals_Equals; Namespace FStar.Sequence.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Sequence.Base.equal @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.equal@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.Sequence.Base.equal @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_803ae797d98998001940f8eff64e413f))
  :named @kick_partial_app_803ae797d98998001940f8eff64e413f))
; kick_partial_app
;;; Fact-ids: Name FStar.Sequence.Base.op_Dollar_Less_Equals; Namespace FStar.Sequence.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Sequence.Base.is_prefix @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.is_prefix@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.Sequence.Base.is_prefix @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_8ead0124aad98bcc1333c187e3f8bb40))
  :named @kick_partial_app_8ead0124aad98bcc1333c187e3f8bb40))
; kick_partial_app
;;; Fact-ids: Name FStar.Sequence.Base.op_Dollar_At; Namespace FStar.Sequence.Base
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Sequence.Base.index @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.index@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_988869ec525c7082aac9d58070308221))
  :named @kick_partial_app_988869ec525c7082aac9d58070308221))
; interpretation_Tm_arrow_02fee3dbfef7fc557baf388528a92704
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(286,36-286,59); use=FStar.Sequence.Base.fsti(286,36-286,59)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_02fee3dbfef7fc557baf388528a92704 @u1 @x2 @x3))
     (and
      ;; def=FStar.Sequence.Base.fsti(286,36-286,59); use=FStar.Sequence.Base.fsti(286,36-286,59)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_02fee3dbfef7fc557baf388528a92704.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_02fee3dbfef7fc557baf388528a92704 @u1 @x2 @x3)))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_02fee3dbfef7fc557baf388528a92704))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_02fee3dbfef7fc557baf388528a92704))
; interpretation_Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2
;;; Fact-ids: Name FStar.Sequence.Base.equal; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(123,16-123,48); use=FStar.Sequence.Base.fsti(123,16-123,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2 @u1))
     (and
      ;; def=FStar.Sequence.Base.fsti(123,16-123,48); use=FStar.Sequence.Base.fsti(123,16-123,48)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Sequence.Base.seq @u1 @x2))
          (HasType @x4 (FStar.Sequence.Base.seq @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2.1))
      (IsTotFun @x0)
      ;; def=FStar.Sequence.Base.fsti(123,16-123,48); use=FStar.Sequence.Base.fsti(123,16-123,48)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2.2))
      ;; def=FStar.Sequence.Base.fsti(123,16-123,48); use=FStar.Sequence.Base.fsti(123,16-123,48)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Sequence.Base.seq @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2 @u1)))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2))
; interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(256,34-256,37); use=FStar.Sequence.Base.fsti(256,30-256,38)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
     (and
      ;; def=FStar.Sequence.Base.fsti(256,34-256,37); use=FStar.Sequence.Base.fsti(256,30-256,38)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.nat) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
; interpretation_Tm_arrow_78db7a73878259478f25351c0588909c
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(231,36-231,58); use=FStar.Sequence.Base.fsti(231,36-231,58)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_78db7a73878259478f25351c0588909c @u1 @x2 @x3))
     (and
      ;; def=FStar.Sequence.Base.fsti(231,36-231,58); use=FStar.Sequence.Base.fsti(231,36-231,58)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u1 @x2 @x3))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_78db7a73878259478f25351c0588909c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_78db7a73878259478f25351c0588909c @u1 @x2 @x3)))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_78db7a73878259478f25351c0588909c))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_78db7a73878259478f25351c0588909c))
; interpretation_Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb
;;; Fact-ids: Name FStar.Sequence.Base.index; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,12-72,57); use=FStar.Sequence.Base.fsti(72,16-72,63)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb @u1))
     (and
      ;; def=FStar.Sequence.Base.fsti(72,12-72,57); use=FStar.Sequence.Base.fsti(72,16-72,63)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Sequence.Base.seq @u1 @x2))
          (HasType @x4 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x2))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb.1))
      (IsTotFun @x0)
      ;; def=FStar.Sequence.Base.fsti(72,12-72,57); use=FStar.Sequence.Base.fsti(72,16-72,63)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb.2))
      ;; def=FStar.Sequence.Base.fsti(72,12-72,57); use=FStar.Sequence.Base.fsti(72,16-72,63)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Sequence.Base.seq @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb @u1)))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb))
; interpretation_Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3
;;; Fact-ids: Name FStar.Sequence.Base.append; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(90,17-90,51); use=FStar.Sequence.Base.fsti(90,17-90,51)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3 @u1))
     (and
      ;; def=FStar.Sequence.Base.fsti(90,17-90,51); use=FStar.Sequence.Base.fsti(90,17-90,51)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Sequence.Base.seq @u1 @x2))
          (HasType @x4 (FStar.Sequence.Base.seq @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) (FStar.Sequence.Base.seq @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3.1))
      (IsTotFun @x0)
      ;; def=FStar.Sequence.Base.fsti(90,17-90,51); use=FStar.Sequence.Base.fsti(90,17-90,51)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3.2))
      ;; def=FStar.Sequence.Base.fsti(90,17-90,51); use=FStar.Sequence.Base.fsti(90,17-90,51)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Sequence.Base.seq @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3 @u1)))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3))
; interpretation_Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3
;;; Fact-ids: Name FStar.Sequence.Base.build; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(81,12-81,46); use=FStar.Sequence.Base.fsti(81,16-81,46)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3 @u1))
     (and
      ;; def=FStar.Sequence.Base.fsti(81,12-81,46); use=FStar.Sequence.Base.fsti(81,16-81,46)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Sequence.Base.seq @u1 @x2))
          (HasType @x4 @x2))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) (FStar.Sequence.Base.seq @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3.1))
      (IsTotFun @x0)
      ;; def=FStar.Sequence.Base.fsti(81,12-81,46); use=FStar.Sequence.Base.fsti(81,16-81,46)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3.2))
      ;; def=FStar.Sequence.Base.fsti(81,12-81,46); use=FStar.Sequence.Base.fsti(81,16-81,46)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Sequence.Base.seq @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3 @u1)))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3))
; interpretation_Tm_arrow_a9d31fb8fc716299b4b825461ca17355
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,50-220,85); use=FStar.Sequence.Base.fsti(220,50-220,85)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a9d31fb8fc716299b4b825461ca17355 @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Sequence.Base.fsti(220,50-220,85); use=FStar.Sequence.Base.fsti(220,50-220,85)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_ab942e165deda51058c658372e5bc9fd @u1 @x2 @x3 @x4))
         (HasType (ApplyTT @x0 @x5) Prims.prop))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_a9d31fb8fc716299b4b825461ca17355.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a9d31fb8fc716299b4b825461ca17355 @u1 @x2 @x3 @x4)))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_a9d31fb8fc716299b4b825461ca17355))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_a9d31fb8fc716299b4b825461ca17355))
; interpretation_Tm_arrow_af8958e51b2f2b506113cd526fbdb451
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,67-242,102); use=FStar.Sequence.Base.fsti(242,67-242,102)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_af8958e51b2f2b506113cd526fbdb451 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.Sequence.Base.fsti(242,67-242,102); use=FStar.Sequence.Base.fsti(242,67-242,102)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae @u1 @x2 @x3 @x4 @x5))
         (HasType (ApplyTT @x0 @x6) Prims.prop))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_af8958e51b2f2b506113cd526fbdb451.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_af8958e51b2f2b506113cd526fbdb451 @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_af8958e51b2f2b506113cd526fbdb451))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_af8958e51b2f2b506113cd526fbdb451))
; interpretation_Tm_arrow_b9f150a8197c4d7cba8da04e80ae965a
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,44-191,76); use=FStar.Sequence.Base.fsti(191,44-191,76)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_b9f150a8197c4d7cba8da04e80ae965a @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Sequence.Base.fsti(191,44-191,76); use=FStar.Sequence.Base.fsti(191,44-191,76)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_a469932a9415ae1262add82d475afe2e @u1 @x2 @x3 @x4))
         (HasType (ApplyTT @x0 @x5) Prims.prop))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_b9f150a8197c4d7cba8da04e80ae965a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_b9f150a8197c4d7cba8da04e80ae965a @u1 @x2 @x3 @x4)))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_b9f150a8197c4d7cba8da04e80ae965a))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_b9f150a8197c4d7cba8da04e80ae965a))
; interpretation_Tm_arrow_e5823aae16550686cee617452906b4b6
;;; Fact-ids: Name FStar.Sequence.Base.length_zero_implies_empty_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(165,28-165,34); use=FStar.Sequence.Base.fsti(165,24-165,35)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e5823aae16550686cee617452906b4b6 @u1 @x2))
     (and
      ;; def=FStar.Sequence.Base.fsti(165,28-165,34); use=FStar.Sequence.Base.fsti(165,24-165,35)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.Sequence.Base.seq @u1 @x2))
         (HasType (ApplyTT @x0 @x3) Prims.prop))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_e5823aae16550686cee617452906b4b6.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e5823aae16550686cee617452906b4b6 @u1 @x2)))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_e5823aae16550686cee617452906b4b6))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_e5823aae16550686cee617452906b4b6))
; interpretation_Tm_arrow_f5160ef1b10f61eb63515552a3aaf88c
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Base.fsti(315,14-315,15)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f5160ef1b10f61eb63515552a3aaf88c @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Base.fsti(315,14-315,15)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_221b0a3a230a2592e694ffc5985b3be4 @u1 @x2 @x3 @x4))
         (HasType (ApplyTT @x0 @x5) Prims.prop))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_f5160ef1b10f61eb63515552a3aaf88c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f5160ef1b10f61eb63515552a3aaf88c @u1 @x2 @x3 @x4)))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_f5160ef1b10f61eb63515552a3aaf88c))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_f5160ef1b10f61eb63515552a3aaf88c))
; interpretation_Tm_arrow_debc1828a95e5cf0c41bbd9af33389c1
;;; Fact-ids: Name FStar.Sequence.Permutation.index_fun; Namespace FStar.Sequence.Permutation
(assert
 (! ;; def=FStar.Sequence.Permutation.fsti(40,29-40,81); use=FStar.Sequence.Permutation.fsti(40,29-40,81)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_debc1828a95e5cf0c41bbd9af33389c1 @u1 @x2 @x3))
     (and
      ;; def=FStar.Sequence.Permutation.fsti(40,29-40,81); use=FStar.Sequence.Permutation.fsti(40,29-40,81)
      (forall ((@x4 Term))
       (! (implies
         (HasType
          @x4
          (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length @u1 @x2 @x3)))
         (HasType
          (ApplyTT @x0 @x4)
          (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length @u1 @x2 @x3))))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_debc1828a95e5cf0c41bbd9af33389c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_debc1828a95e5cf0c41bbd9af33389c1 @u1 @x2 @x3)))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_debc1828a95e5cf0c41bbd9af33389c1))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_debc1828a95e5cf0c41bbd9af33389c1))
; interpretation_Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a
;;; Fact-ids: Name Prims.hasEq; Namespace Prims
(assert
 (! ;; def=Prims.fst(86,13-86,30); use=Prims.fst(86,13-86,30)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u1))
     (and
      ;; def=Prims.fst(86,13-86,30); use=Prims.fst(86,13-86,30)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (HasType (ApplyTT @x0 @x2) Prims.prop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Prims_interpretation_Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u1)))
    :qid Prims_interpretation_Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a))
  :named Prims_interpretation_Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a))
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
;;; Fact-ids: Name FStar.Sequence.Base.seq; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(39,8-39,11); use=FStar.Sequence.Base.fsti(39,8-39,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Sequence.Base.seq @u0 @x1)))
    :pattern ((FStar.Sequence.Base.seq @u0 @x1))
    :qid constructor_distinct_FStar.Sequence.Base.seq))
  :named constructor_distinct_FStar.Sequence.Base.seq))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Equation for FStar.Sequence.Base.all_seq_facts
;;; Fact-ids: Name FStar.Sequence.Base.all_seq_facts; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(564,4-564,17); use=FStar.Sequence.Base.fsti(564,4-564,17)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.all_seq_facts @u0)
     (Prims.l_and
      (Prims.l_and
       (Prims.l_and
        (Prims.l_and
         (Prims.l_and
          (Prims.l_and
           (Prims.l_and
            (Prims.l_and
             (Prims.l_and
              (Prims.l_and
               (Prims.l_and
                (Prims.l_and
                 (Prims.l_and
                  (Prims.l_and
                   (Prims.l_and
                    (Prims.l_and
                     (Prims.l_and
                      (Prims.l_and
                       (Prims.l_and
                        (Prims.l_and
                         (Prims.l_and
                          (Prims.l_and
                           (Prims.l_and
                            (Prims.l_and
                             (Prims.l_and
                              (Prims.l_and
                               (Prims.l_and
                                (Prims.l_and
                                 (Prims.l_and
                                  (Prims.l_and
                                   (Prims.l_and
                                    (Prims.l_and
                                     (Prims.l_and
                                      (Prims.l_and
                                       (Prims.l_and
                                        (Prims.l_and
                                         (FStar.Sequence.Base.length_of_empty_is_zero_fact @u0)
                                         (FStar.Sequence.Base.length_zero_implies_empty_fact @u0))
                                        (FStar.Sequence.Base.singleton_length_one_fact @u0))
                                       (FStar.Sequence.Base.build_increments_length_fact @u0))
                                      (FStar.Sequence.Base.index_into_build_fact @u0 Tm_unit))
                                     (FStar.Sequence.Base.append_sums_lengths_fact @u0))
                                    (FStar.Sequence.Base.index_into_singleton_fact @u0 Tm_unit))
                                   (FStar.Sequence.Base.index_after_append_fact @u0 Tm_unit))
                                  (FStar.Sequence.Base.update_maintains_length_fact @u0))
                                 (FStar.Sequence.Base.update_then_index_fact @u0))
                                (FStar.Sequence.Base.contains_iff_exists_index_fact @u0))
                               (FStar.Sequence.Base.empty_doesnt_contain_anything_fact @u0))
                              (FStar.Sequence.Base.build_contains_equiv_fact @u0))
                             (FStar.Sequence.Base.take_contains_equiv_exists_fact @u0))
                            (FStar.Sequence.Base.drop_contains_equiv_exists_fact @u0))
                           (FStar.Sequence.Base.equal_def_fact @u0))
                          (FStar.Sequence.Base.extensionality_fact @u0))
                         (FStar.Sequence.Base.is_prefix_def_fact @u0))
                        (FStar.Sequence.Base.take_length_fact @u0))
                       (FStar.Sequence.Base.index_into_take_fact @u0 Tm_unit))
                      (FStar.Sequence.Base.drop_length_fact @u0))
                     (FStar.Sequence.Base.index_into_drop_fact @u0 Tm_unit))
                    (FStar.Sequence.Base.drop_index_offset_fact @u0 Tm_unit))
                   (FStar.Sequence.Base.append_then_take_or_drop_fact @u0 Tm_unit))
                  (FStar.Sequence.Base.take_commutes_with_in_range_update_fact @u0 Tm_unit))
                 (FStar.Sequence.Base.take_ignores_out_of_range_update_fact @u0 Tm_unit))
                (FStar.Sequence.Base.drop_commutes_with_in_range_update_fact @u0 Tm_unit))
               (FStar.Sequence.Base.drop_ignores_out_of_range_update_fact @u0 Tm_unit))
              (FStar.Sequence.Base.drop_commutes_with_build_fact @u0 Tm_unit))
             (FStar.Sequence.Base.rank_def_fact @u0))
            (FStar.Sequence.Base.element_ranks_less_fact @u0))
           (FStar.Sequence.Base.drop_ranks_less_fact @u0))
          (FStar.Sequence.Base.take_ranks_less_fact @u0))
         (FStar.Sequence.Base.append_take_drop_ranks_less_fact @u0))
        (FStar.Sequence.Base.drop_zero_fact @u0))
       (FStar.Sequence.Base.take_zero_fact @u0))
      (FStar.Sequence.Base.drop_then_drop_fact @u0 Tm_unit)))
    :pattern ((FStar.Sequence.Base.all_seq_facts @u0))
    :qid defn_equation_FStar.Sequence.Base.all_seq_facts))
  :named defn_equation_FStar.Sequence.Base.all_seq_facts))
; Equation for FStar.Sequence.Base.append_sums_lengths_fact
;;; Fact-ids: Name FStar.Sequence.Base.append_sums_lengths_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(201,12-201,36); use=FStar.Sequence.Base.fsti(201,12-201,36)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.append_sums_lengths_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037 @u0)))
    :pattern ((FStar.Sequence.Base.append_sums_lengths_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.append_sums_lengths_fact))
  :named defn_equation_FStar.Sequence.Base.append_sums_lengths_fact))
; Equation for FStar.Sequence.Base.append_take_drop_ranks_less_fact
;;; Fact-ids: Name FStar.Sequence.Base.append_take_drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(527,12-527,44); use=FStar.Sequence.Base.fsti(527,12-527,44)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.append_take_drop_ranks_less_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_65b424fe635f03728a0a355c8501d87e @u0)))
    :pattern ((FStar.Sequence.Base.append_take_drop_ranks_less_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.append_take_drop_ranks_less_fact))
  :named defn_equation_FStar.Sequence.Base.append_take_drop_ranks_less_fact))
; Equation for FStar.Sequence.Base.append_then_take_or_drop_fact
;;; Fact-ids: Name FStar.Sequence.Base.append_then_take_or_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(412,12-412,41); use=FStar.Sequence.Base.fsti(412,12-412,41)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.append_then_take_or_drop_fact @u0 @x1)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_fa388bd14d1f37066c80a0239ba94b12 @u0)))
    :pattern ((FStar.Sequence.Base.append_then_take_or_drop_fact @u0 @x1))
    :qid defn_equation_FStar.Sequence.Base.append_then_take_or_drop_fact))
  :named defn_equation_FStar.Sequence.Base.append_then_take_or_drop_fact))
; Equation for FStar.Sequence.Base.build_contains_equiv_fact
;;; Fact-ids: Name FStar.Sequence.Base.build_contains_equiv_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(273,12-273,37); use=FStar.Sequence.Base.fsti(273,12-273,37)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.build_contains_equiv_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_a29c14cc8769b5fc8264273c81750697 @u0)))
    :pattern ((FStar.Sequence.Base.build_contains_equiv_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.build_contains_equiv_fact))
  :named defn_equation_FStar.Sequence.Base.build_contains_equiv_fact))
; Equation for FStar.Sequence.Base.build_increments_length_fact
;;; Fact-ids: Name FStar.Sequence.Base.build_increments_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(180,12-180,40); use=FStar.Sequence.Base.fsti(180,12-180,40)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.build_increments_length_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_4868be7d593c50694a0c86cba212f1e0 @u0)))
    :pattern ((FStar.Sequence.Base.build_increments_length_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.build_increments_length_fact))
  :named defn_equation_FStar.Sequence.Base.build_increments_length_fact))
; Equation for FStar.Sequence.Base.contains_iff_exists_index_fact
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(254,12-254,42); use=FStar.Sequence.Base.fsti(254,12-254,42)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.contains_iff_exists_index_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_f44affb4b17b0be7dc6eba354f798d4c @u0)))
    :pattern ((FStar.Sequence.Base.contains_iff_exists_index_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.contains_iff_exists_index_fact))
  :named defn_equation_FStar.Sequence.Base.contains_iff_exists_index_fact))
; Equation for FStar.Sequence.Base.drop_commutes_with_build_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(474,12-474,41); use=FStar.Sequence.Base.fsti(474,12-474,41)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.drop_commutes_with_build_fact @u0 @x1)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_70280b6c57e696921cb5cfdce2479e09 @u0)))
    :pattern ((FStar.Sequence.Base.drop_commutes_with_build_fact @u0 @x1))
    :qid defn_equation_FStar.Sequence.Base.drop_commutes_with_build_fact))
  :named defn_equation_FStar.Sequence.Base.drop_commutes_with_build_fact))
; Equation for FStar.Sequence.Base.drop_commutes_with_in_range_update_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(448,12-448,51); use=FStar.Sequence.Base.fsti(448,12-448,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.drop_commutes_with_in_range_update_fact @u0 @x1)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a @u0)))
    :pattern ((FStar.Sequence.Base.drop_commutes_with_in_range_update_fact @u0 @x1))
    :qid defn_equation_FStar.Sequence.Base.drop_commutes_with_in_range_update_fact))
  :named defn_equation_FStar.Sequence.Base.drop_commutes_with_in_range_update_fact))
; Equation for FStar.Sequence.Base.drop_contains_equiv_exists_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(298,12-298,43); use=FStar.Sequence.Base.fsti(298,12-298,43)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.drop_contains_equiv_exists_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_74cf89a5d1d287cea6f264d7eb30944a @u0)))
    :pattern ((FStar.Sequence.Base.drop_contains_equiv_exists_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.drop_contains_equiv_exists_fact))
  :named defn_equation_FStar.Sequence.Base.drop_contains_equiv_exists_fact))
; Equation for FStar.Sequence.Base.drop_ignores_out_of_range_update_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(462,12-462,49); use=FStar.Sequence.Base.fsti(462,12-462,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.drop_ignores_out_of_range_update_fact @u0 @x1)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_556ab7ab1e52a957c45672d87ed311e8 @u0)))
    :pattern ((FStar.Sequence.Base.drop_ignores_out_of_range_update_fact @u0 @x1))
    :qid defn_equation_FStar.Sequence.Base.drop_ignores_out_of_range_update_fact))
  :named defn_equation_FStar.Sequence.Base.drop_ignores_out_of_range_update_fact))
; Equation for FStar.Sequence.Base.drop_index_offset_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_index_offset_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(397,12-397,34); use=FStar.Sequence.Base.fsti(397,12-397,34)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.drop_index_offset_fact @u0 @x1)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_66bbee83506544a8138fef5619f415b9 @u0)))
    :pattern ((FStar.Sequence.Base.drop_index_offset_fact @u0 @x1))
    :qid defn_equation_FStar.Sequence.Base.drop_index_offset_fact))
  :named defn_equation_FStar.Sequence.Base.drop_index_offset_fact))
; Equation for FStar.Sequence.Base.drop_length_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(371,12-371,28); use=FStar.Sequence.Base.fsti(371,12-371,28)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.drop_length_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd @u0)))
    :pattern ((FStar.Sequence.Base.drop_length_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.drop_length_fact))
  :named defn_equation_FStar.Sequence.Base.drop_length_fact))
; Equation for FStar.Sequence.Base.drop_ranks_less_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(499,12-499,32); use=FStar.Sequence.Base.fsti(499,12-499,32)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.drop_ranks_less_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_22069a172c56fc0ceb788d820e7b177e @u0)))
    :pattern ((FStar.Sequence.Base.drop_ranks_less_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.drop_ranks_less_fact))
  :named defn_equation_FStar.Sequence.Base.drop_ranks_less_fact))
; Equation for FStar.Sequence.Base.drop_then_drop_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_then_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(555,12-555,31); use=FStar.Sequence.Base.fsti(555,12-555,31)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.drop_then_drop_fact @u0 @x1)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_9f5c2f6307be795fceb49c4d3977cca5 @u0)))
    :pattern ((FStar.Sequence.Base.drop_then_drop_fact @u0 @x1))
    :qid defn_equation_FStar.Sequence.Base.drop_then_drop_fact))
  :named defn_equation_FStar.Sequence.Base.drop_then_drop_fact))
; Equation for FStar.Sequence.Base.drop_zero_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(536,12-536,26); use=FStar.Sequence.Base.fsti(536,12-536,26)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.drop_zero_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee @u0)))
    :pattern ((FStar.Sequence.Base.drop_zero_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.drop_zero_fact))
  :named defn_equation_FStar.Sequence.Base.drop_zero_fact))
; Equation for FStar.Sequence.Base.element_ranks_less_fact
;;; Fact-ids: Name FStar.Sequence.Base.element_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(489,12-489,35); use=FStar.Sequence.Base.fsti(489,12-489,35)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.element_ranks_less_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_c1e53a2c41a859287b57cbda24e18e37 @u0)))
    :pattern ((FStar.Sequence.Base.element_ranks_less_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.element_ranks_less_fact))
  :named defn_equation_FStar.Sequence.Base.element_ranks_less_fact))
; Equation for FStar.Sequence.Base.empty_doesnt_contain_anything_fact
;;; Fact-ids: Name FStar.Sequence.Base.empty_doesnt_contain_anything_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(264,12-264,46); use=FStar.Sequence.Base.fsti(264,12-264,46)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.empty_doesnt_contain_anything_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_86473cec78b2ecfc16387058cf9f8d0e @u0)))
    :pattern ((FStar.Sequence.Base.empty_doesnt_contain_anything_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.empty_doesnt_contain_anything_fact))
  :named defn_equation_FStar.Sequence.Base.empty_doesnt_contain_anything_fact))
; Equation for FStar.Sequence.Base.equal_def_fact
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(311,12-311,26); use=FStar.Sequence.Base.fsti(311,12-311,26)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.equal_def_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_95ad888ae7effdf97daaf92bebe22cb9 @u0)))
    :pattern ((FStar.Sequence.Base.equal_def_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.equal_def_fact))
  :named defn_equation_FStar.Sequence.Base.equal_def_fact))
; Equation for FStar.Sequence.Base.extensionality_fact
;;; Fact-ids: Name FStar.Sequence.Base.extensionality_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(323,12-323,31); use=FStar.Sequence.Base.fsti(323,12-323,31)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.extensionality_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_d92f5ae918ff8257c4ef99a370103dd6 @u0)))
    :pattern ((FStar.Sequence.Base.extensionality_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.extensionality_fact))
  :named defn_equation_FStar.Sequence.Base.extensionality_fact))
; Equation for FStar.Sequence.Base.index_after_append_fact
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(219,12-219,35); use=FStar.Sequence.Base.fsti(219,12-219,35)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.index_after_append_fact @u0 @x1)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_8d358181fb543677b26f55a7904e4031 @u0)))
    :pattern ((FStar.Sequence.Base.index_after_append_fact @u0 @x1))
    :qid defn_equation_FStar.Sequence.Base.index_after_append_fact))
  :named defn_equation_FStar.Sequence.Base.index_after_append_fact))
; Equation for FStar.Sequence.Base.index_into_build_fact
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(190,12-190,33); use=FStar.Sequence.Base.fsti(190,12-190,33)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.index_into_build_fact @u0 @x1)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58 @u0)))
    :pattern ((FStar.Sequence.Base.index_into_build_fact @u0 @x1))
    :qid defn_equation_FStar.Sequence.Base.index_into_build_fact))
  :named defn_equation_FStar.Sequence.Base.index_into_build_fact))
; Equation for FStar.Sequence.Base.index_into_drop_fact
;;; Fact-ids: Name FStar.Sequence.Base.index_into_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(384,12-384,32); use=FStar.Sequence.Base.fsti(384,12-384,32)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.index_into_drop_fact @u0 @x1)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_9ead8e6cde55e30081a5ecd79dade35b @u0)))
    :pattern ((FStar.Sequence.Base.index_into_drop_fact @u0 @x1))
    :qid defn_equation_FStar.Sequence.Base.index_into_drop_fact))
  :named defn_equation_FStar.Sequence.Base.index_into_drop_fact))
; Equation for FStar.Sequence.Base.index_into_singleton_fact
;;; Fact-ids: Name FStar.Sequence.Base.index_into_singleton_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(209,12-209,37); use=FStar.Sequence.Base.fsti(209,12-209,37)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.index_into_singleton_fact @u0 @x1)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea @u0)))
    :pattern ((FStar.Sequence.Base.index_into_singleton_fact @u0 @x1))
    :qid defn_equation_FStar.Sequence.Base.index_into_singleton_fact))
  :named defn_equation_FStar.Sequence.Base.index_into_singleton_fact))
; Equation for FStar.Sequence.Base.index_into_take_fact
;;; Fact-ids: Name FStar.Sequence.Base.index_into_take_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(361,12-361,32); use=FStar.Sequence.Base.fsti(361,12-361,32)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.index_into_take_fact @u0 @x1)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_302d626478169f0b02fc58261f2406b3 @u0)))
    :pattern ((FStar.Sequence.Base.index_into_take_fact @u0 @x1))
    :qid defn_equation_FStar.Sequence.Base.index_into_take_fact))
  :named defn_equation_FStar.Sequence.Base.index_into_take_fact))
; Equation for FStar.Sequence.Base.is_prefix_def_fact
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(336,12-336,30); use=FStar.Sequence.Base.fsti(336,12-336,30)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.is_prefix_def_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_1ada9c02d256ad954b52b91efd105150 @u0)))
    :pattern ((FStar.Sequence.Base.is_prefix_def_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.is_prefix_def_fact))
  :named defn_equation_FStar.Sequence.Base.is_prefix_def_fact))
; Equation for FStar.Sequence.Base.length_of_empty_is_zero_fact
;;; Fact-ids: Name FStar.Sequence.Base.length_of_empty_is_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(156,12-156,40); use=FStar.Sequence.Base.fsti(156,12-156,40)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.length_of_empty_is_zero_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_3f61847578758d35759ddb879673a3ba @u0)))
    :pattern ((FStar.Sequence.Base.length_of_empty_is_zero_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.length_of_empty_is_zero_fact))
  :named defn_equation_FStar.Sequence.Base.length_of_empty_is_zero_fact))
; Equation for FStar.Sequence.Base.length_zero_implies_empty_fact
;;; Fact-ids: Name FStar.Sequence.Base.length_zero_implies_empty_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(164,12-164,42); use=FStar.Sequence.Base.fsti(164,12-164,42)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.length_zero_implies_empty_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_64aa22b2c983112b763b0cb478d22dd3 @u0)))
    :pattern ((FStar.Sequence.Base.length_zero_implies_empty_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.length_zero_implies_empty_fact))
  :named defn_equation_FStar.Sequence.Base.length_zero_implies_empty_fact))
; Equation for FStar.Sequence.Base.rank_def_fact
;;; Fact-ids: Name FStar.Sequence.Base.rank_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(480,12-480,25); use=FStar.Sequence.Base.fsti(480,12-480,25)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.rank_def_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8 @u0)))
    :pattern ((FStar.Sequence.Base.rank_def_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.rank_def_fact))
  :named defn_equation_FStar.Sequence.Base.rank_def_fact))
; Equation for FStar.Sequence.Base.singleton_length_one_fact
;;; Fact-ids: Name FStar.Sequence.Base.singleton_length_one_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(171,12-171,37); use=FStar.Sequence.Base.fsti(171,12-171,37)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.singleton_length_one_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_89bea7ef285f273994c80cbba3bda413 @u0)))
    :pattern ((FStar.Sequence.Base.singleton_length_one_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.singleton_length_one_fact))
  :named defn_equation_FStar.Sequence.Base.singleton_length_one_fact))
; Equation for FStar.Sequence.Base.take_commutes_with_in_range_update_fact
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(424,12-424,51); use=FStar.Sequence.Base.fsti(424,12-424,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.take_commutes_with_in_range_update_fact @u0 @x1)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_4e7dedf32184306271715862156c3c04 @u0)))
    :pattern ((FStar.Sequence.Base.take_commutes_with_in_range_update_fact @u0 @x1))
    :qid defn_equation_FStar.Sequence.Base.take_commutes_with_in_range_update_fact))
  :named defn_equation_FStar.Sequence.Base.take_commutes_with_in_range_update_fact))
; Equation for FStar.Sequence.Base.take_contains_equiv_exists_fact
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(285,12-285,43); use=FStar.Sequence.Base.fsti(285,12-285,43)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.take_contains_equiv_exists_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_6c48df9c39f9a0742957bb80259acd6b @u0)))
    :pattern ((FStar.Sequence.Base.take_contains_equiv_exists_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.take_contains_equiv_exists_fact))
  :named defn_equation_FStar.Sequence.Base.take_contains_equiv_exists_fact))
; Equation for FStar.Sequence.Base.take_ignores_out_of_range_update_fact
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(436,12-436,49); use=FStar.Sequence.Base.fsti(436,12-436,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.take_ignores_out_of_range_update_fact @u0 @x1)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_d0f10085d08445dbfe5ffedb31b98f42 @u0)))
    :pattern ((FStar.Sequence.Base.take_ignores_out_of_range_update_fact @u0 @x1))
    :qid defn_equation_FStar.Sequence.Base.take_ignores_out_of_range_update_fact))
  :named defn_equation_FStar.Sequence.Base.take_ignores_out_of_range_update_fact))
; Equation for FStar.Sequence.Base.take_length_fact
;;; Fact-ids: Name FStar.Sequence.Base.take_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(348,12-348,28); use=FStar.Sequence.Base.fsti(348,12-348,28)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.take_length_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_5f54611748f16fa67cb919aa85e273bb @u0)))
    :pattern ((FStar.Sequence.Base.take_length_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.take_length_fact))
  :named defn_equation_FStar.Sequence.Base.take_length_fact))
; Equation for FStar.Sequence.Base.take_ranks_less_fact
;;; Fact-ids: Name FStar.Sequence.Base.take_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(512,12-512,32); use=FStar.Sequence.Base.fsti(512,12-512,32)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.take_ranks_less_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_bd076f603bdbc752dd7141c3c98628d6 @u0)))
    :pattern ((FStar.Sequence.Base.take_ranks_less_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.take_ranks_less_fact))
  :named defn_equation_FStar.Sequence.Base.take_ranks_less_fact))
; Equation for FStar.Sequence.Base.take_zero_fact
;;; Fact-ids: Name FStar.Sequence.Base.take_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(545,12-545,26); use=FStar.Sequence.Base.fsti(545,12-545,26)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.take_zero_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c @u0)))
    :pattern ((FStar.Sequence.Base.take_zero_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.take_zero_fact))
  :named defn_equation_FStar.Sequence.Base.take_zero_fact))
; Equation for FStar.Sequence.Base.update_maintains_length_fact
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(230,12-230,40); use=FStar.Sequence.Base.fsti(230,12-230,40)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.update_maintains_length_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_19ec8aaff27090d9e0464fd74e6464d0 @u0)))
    :pattern ((FStar.Sequence.Base.update_maintains_length_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.update_maintains_length_fact))
  :named defn_equation_FStar.Sequence.Base.update_maintains_length_fact))
; Equation for FStar.Sequence.Base.update_then_index_fact
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(241,12-241,34); use=FStar.Sequence.Base.fsti(241,12-241,34)
  (forall ((@u0 Universe))
   (! (=
     (FStar.Sequence.Base.update_then_index_fact @u0)
     (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_226980d47f02bb277fa3a3454c1e0d86 @u0)))
    :pattern ((FStar.Sequence.Base.update_then_index_fact @u0))
    :qid defn_equation_FStar.Sequence.Base.update_then_index_fact))
  :named defn_equation_FStar.Sequence.Base.update_then_index_fact))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.Sequence.Base.all_seq_facts
;;; Fact-ids: Name FStar.Sequence.Base.all_seq_facts; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(564,4-564,17); use=FStar.Sequence.Base.fsti(564,4-564,17)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.all_seq_facts @u0))
     ;; def=FStar.Sequence.Base.fsti(565,4-601,31); use=FStar.Sequence.Base.fsti(565,4-601,31)
     (and
      ;; def=FStar.Sequence.Base.fsti(565,4-565,36); use=FStar.Sequence.Base.fsti(565,4-565,36)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(565,4-565,36); use=FStar.Sequence.Base.fsti(565,4-565,36)
       (FStar.Sequence.Base.length_of_empty_is_zero_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(566,5-566,39); use=FStar.Sequence.Base.fsti(566,5-566,39)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(566,5-566,39); use=FStar.Sequence.Base.fsti(566,5-566,39)
       (FStar.Sequence.Base.length_zero_implies_empty_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(567,5-567,34); use=FStar.Sequence.Base.fsti(567,5-567,34)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(567,5-567,34); use=FStar.Sequence.Base.fsti(567,5-567,34)
       (FStar.Sequence.Base.singleton_length_one_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(568,5-568,37); use=FStar.Sequence.Base.fsti(568,5-568,37)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(568,5-568,37); use=FStar.Sequence.Base.fsti(568,5-568,37)
       (FStar.Sequence.Base.build_increments_length_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(569,5-569,33); use=FStar.Sequence.Base.fsti(569,5-569,33)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(569,5-569,33); use=FStar.Sequence.Base.fsti(569,5-569,33)
       (FStar.Sequence.Base.index_into_build_fact @u0 Tm_unit))
      ;; def=FStar.Sequence.Base.fsti(570,5-570,33); use=FStar.Sequence.Base.fsti(570,5-570,33)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(570,5-570,33); use=FStar.Sequence.Base.fsti(570,5-570,33)
       (FStar.Sequence.Base.append_sums_lengths_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(571,5-571,37); use=FStar.Sequence.Base.fsti(571,5-571,37)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(571,5-571,37); use=FStar.Sequence.Base.fsti(571,5-571,37)
       (FStar.Sequence.Base.index_into_singleton_fact @u0 Tm_unit))
      ;; def=FStar.Sequence.Base.fsti(572,5-572,35); use=FStar.Sequence.Base.fsti(572,5-572,35)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(572,5-572,35); use=FStar.Sequence.Base.fsti(572,5-572,35)
       (FStar.Sequence.Base.index_after_append_fact @u0 Tm_unit))
      ;; def=FStar.Sequence.Base.fsti(573,5-573,37); use=FStar.Sequence.Base.fsti(573,5-573,37)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(573,5-573,37); use=FStar.Sequence.Base.fsti(573,5-573,37)
       (FStar.Sequence.Base.update_maintains_length_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(574,5-574,31); use=FStar.Sequence.Base.fsti(574,5-574,31)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(574,5-574,31); use=FStar.Sequence.Base.fsti(574,5-574,31)
       (FStar.Sequence.Base.update_then_index_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(575,5-575,39); use=FStar.Sequence.Base.fsti(575,5-575,39)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(575,5-575,39); use=FStar.Sequence.Base.fsti(575,5-575,39)
       (FStar.Sequence.Base.contains_iff_exists_index_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(576,5-576,43); use=FStar.Sequence.Base.fsti(576,5-576,43)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(576,5-576,43); use=FStar.Sequence.Base.fsti(576,5-576,43)
       (FStar.Sequence.Base.empty_doesnt_contain_anything_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(577,5-577,34); use=FStar.Sequence.Base.fsti(577,5-577,34)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(577,5-577,34); use=FStar.Sequence.Base.fsti(577,5-577,34)
       (FStar.Sequence.Base.build_contains_equiv_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(578,5-578,40); use=FStar.Sequence.Base.fsti(578,5-578,40)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(578,5-578,40); use=FStar.Sequence.Base.fsti(578,5-578,40)
       (FStar.Sequence.Base.take_contains_equiv_exists_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(579,5-579,40); use=FStar.Sequence.Base.fsti(579,5-579,40)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(579,5-579,40); use=FStar.Sequence.Base.fsti(579,5-579,40)
       (FStar.Sequence.Base.drop_contains_equiv_exists_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(580,5-580,23); use=FStar.Sequence.Base.fsti(580,5-580,23)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(580,5-580,23); use=FStar.Sequence.Base.fsti(580,5-580,23)
       (FStar.Sequence.Base.equal_def_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(581,5-581,28); use=FStar.Sequence.Base.fsti(581,5-581,28)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(581,5-581,28); use=FStar.Sequence.Base.fsti(581,5-581,28)
       (FStar.Sequence.Base.extensionality_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(582,5-582,27); use=FStar.Sequence.Base.fsti(582,5-582,27)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(582,5-582,27); use=FStar.Sequence.Base.fsti(582,5-582,27)
       (FStar.Sequence.Base.is_prefix_def_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(583,5-583,25); use=FStar.Sequence.Base.fsti(583,5-583,25)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(583,5-583,25); use=FStar.Sequence.Base.fsti(583,5-583,25)
       (FStar.Sequence.Base.take_length_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(584,5-584,32); use=FStar.Sequence.Base.fsti(584,5-584,32)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(584,5-584,32); use=FStar.Sequence.Base.fsti(584,5-584,32)
       (FStar.Sequence.Base.index_into_take_fact @u0 Tm_unit))
      ;; def=FStar.Sequence.Base.fsti(585,5-585,25); use=FStar.Sequence.Base.fsti(585,5-585,25)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(585,5-585,25); use=FStar.Sequence.Base.fsti(585,5-585,25)
       (FStar.Sequence.Base.drop_length_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(586,5-586,32); use=FStar.Sequence.Base.fsti(586,5-586,32)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(586,5-586,32); use=FStar.Sequence.Base.fsti(586,5-586,32)
       (FStar.Sequence.Base.index_into_drop_fact @u0 Tm_unit))
      ;; def=FStar.Sequence.Base.fsti(587,5-587,34); use=FStar.Sequence.Base.fsti(587,5-587,34)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(587,5-587,34); use=FStar.Sequence.Base.fsti(587,5-587,34)
       (FStar.Sequence.Base.drop_index_offset_fact @u0 Tm_unit))
      ;; def=FStar.Sequence.Base.fsti(588,5-588,41); use=FStar.Sequence.Base.fsti(588,5-588,41)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(588,5-588,41); use=FStar.Sequence.Base.fsti(588,5-588,41)
       (FStar.Sequence.Base.append_then_take_or_drop_fact @u0 Tm_unit))
      ;; def=FStar.Sequence.Base.fsti(589,5-589,51); use=FStar.Sequence.Base.fsti(589,5-589,51)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(589,5-589,51); use=FStar.Sequence.Base.fsti(589,5-589,51)
       (FStar.Sequence.Base.take_commutes_with_in_range_update_fact @u0 Tm_unit))
      ;; def=FStar.Sequence.Base.fsti(590,5-590,49); use=FStar.Sequence.Base.fsti(590,5-590,49)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(590,5-590,49); use=FStar.Sequence.Base.fsti(590,5-590,49)
       (FStar.Sequence.Base.take_ignores_out_of_range_update_fact @u0 Tm_unit))
      ;; def=FStar.Sequence.Base.fsti(591,5-591,51); use=FStar.Sequence.Base.fsti(591,5-591,51)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(591,5-591,51); use=FStar.Sequence.Base.fsti(591,5-591,51)
       (FStar.Sequence.Base.drop_commutes_with_in_range_update_fact @u0 Tm_unit))
      ;; def=FStar.Sequence.Base.fsti(592,5-592,49); use=FStar.Sequence.Base.fsti(592,5-592,49)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(592,5-592,49); use=FStar.Sequence.Base.fsti(592,5-592,49)
       (FStar.Sequence.Base.drop_ignores_out_of_range_update_fact @u0 Tm_unit))
      ;; def=FStar.Sequence.Base.fsti(593,5-593,41); use=FStar.Sequence.Base.fsti(593,5-593,41)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(593,5-593,41); use=FStar.Sequence.Base.fsti(593,5-593,41)
       (FStar.Sequence.Base.drop_commutes_with_build_fact @u0 Tm_unit))
      ;; def=FStar.Sequence.Base.fsti(594,5-594,22); use=FStar.Sequence.Base.fsti(594,5-594,22)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(594,5-594,22); use=FStar.Sequence.Base.fsti(594,5-594,22)
       (FStar.Sequence.Base.rank_def_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(595,5-595,32); use=FStar.Sequence.Base.fsti(595,5-595,32)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(595,5-595,32); use=FStar.Sequence.Base.fsti(595,5-595,32)
       (FStar.Sequence.Base.element_ranks_less_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(596,5-596,29); use=FStar.Sequence.Base.fsti(596,5-596,29)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(596,5-596,29); use=FStar.Sequence.Base.fsti(596,5-596,29)
       (FStar.Sequence.Base.drop_ranks_less_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(597,5-597,29); use=FStar.Sequence.Base.fsti(597,5-597,29)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(597,5-597,29); use=FStar.Sequence.Base.fsti(597,5-597,29)
       (FStar.Sequence.Base.take_ranks_less_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(598,5-598,41); use=FStar.Sequence.Base.fsti(598,5-598,41)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(598,5-598,41); use=FStar.Sequence.Base.fsti(598,5-598,41)
       (FStar.Sequence.Base.append_take_drop_ranks_less_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(599,5-599,23); use=FStar.Sequence.Base.fsti(599,5-599,23)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(599,5-599,23); use=FStar.Sequence.Base.fsti(599,5-599,23)
       (FStar.Sequence.Base.drop_zero_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(600,5-600,23); use=FStar.Sequence.Base.fsti(600,5-600,23)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(600,5-600,23); use=FStar.Sequence.Base.fsti(600,5-600,23)
       (FStar.Sequence.Base.take_zero_fact @u0))
      ;; def=FStar.Sequence.Base.fsti(601,5-601,31); use=FStar.Sequence.Base.fsti(601,5-601,31)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(601,5-601,31); use=FStar.Sequence.Base.fsti(601,5-601,31)
       (FStar.Sequence.Base.drop_then_drop_fact @u0 Tm_unit))))
    :pattern ((FStar.Sequence.Base.all_seq_facts @u0))
    :qid equation_FStar.Sequence.Base.all_seq_facts))
  :named equation_FStar.Sequence.Base.all_seq_facts))
; Equation for FStar.Sequence.Base.append_sums_lengths_fact
;;; Fact-ids: Name FStar.Sequence.Base.append_sums_lengths_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(201,12-201,36); use=FStar.Sequence.Base.fsti(201,12-201,36)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.append_sums_lengths_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(202,2-203,49); use=FStar.Sequence.Base.fsti(202,2-203,49)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1)))
        ;; def=FStar.Sequence.Base.fsti(203,4-203,49); use=FStar.Sequence.Base.fsti(203,4-203,49)
        (=
         (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.append @u0 @x1 @x2 @x3))
         (Prims.op_Addition
          (FStar.Sequence.Base.length @u0 @x1 @x2)
          (FStar.Sequence.Base.length @u0 @x1 @x3))))
       :pattern ((FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.append @u0 @x1 @x2 @x3)))
       :qid equation_FStar.Sequence.Base.append_sums_lengths_fact.1)))
    :pattern ((FStar.Sequence.Base.append_sums_lengths_fact @u0))
    :qid equation_FStar.Sequence.Base.append_sums_lengths_fact))
  :named equation_FStar.Sequence.Base.append_sums_lengths_fact))
; Equation for FStar.Sequence.Base.append_take_drop_ranks_less_fact
;;; Fact-ids: Name FStar.Sequence.Base.append_take_drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(527,12-527,44); use=FStar.Sequence.Base.fsti(527,12-527,44)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.append_take_drop_ranks_less_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(528,2-529,80); use=FStar.Sequence.Base.fsti(528,2-529,80)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         (HasType @x4 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThan @x3 @x4))
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x4 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(529,31-529,80); use=FStar.Sequence.Base.fsti(529,31-529,80)
        (Valid
         ;; def=FStar.Sequence.Base.fsti(529,31-529,80); use=FStar.Sequence.Base.fsti(529,31-529,80)
         (Prims.precedes
          U_zero
          U_zero
          Prims.nat
          Prims.nat
          (FStar.Sequence.Base.length
           @u0
           @x1
           (FStar.Sequence.Base.append
            @u0
            @x1
            (FStar.Sequence.Base.take @u0 @x1 @x2 @x3)
            (FStar.Sequence.Base.drop @u0 @x1 @x2 @x4)))
          (FStar.Sequence.Base.length @u0 @x1 @x2))))
       :pattern
        ((FStar.Sequence.Base.length
          @u0
          @x1
          (FStar.Sequence.Base.append
           @u0
           @x1
           (FStar.Sequence.Base.take @u0 @x1 @x2 @x3)
           (FStar.Sequence.Base.drop @u0 @x1 @x2 @x4))))
       :qid equation_FStar.Sequence.Base.append_take_drop_ranks_less_fact.1)))
    :pattern ((FStar.Sequence.Base.append_take_drop_ranks_less_fact @u0))
    :qid equation_FStar.Sequence.Base.append_take_drop_ranks_less_fact))
  :named equation_FStar.Sequence.Base.append_take_drop_ranks_less_fact))
; Equation for FStar.Sequence.Base.append_then_take_or_drop_fact
;;; Fact-ids: Name FStar.Sequence.Base.append_then_take_or_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(412,12-412,41); use=FStar.Sequence.Base.fsti(412,12-412,41)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (FStar.Sequence.Base.append_then_take_or_drop_fact @u0 @x1))
     ;; def=FStar.Sequence.Base.fsti(413,2-415,73); use=FStar.Sequence.Base.fsti(413,2-415,73)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_type @u0))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x4 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x5 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(415,4-415,16); use=FStar.Sequence.Base.fsti(415,4-415,16)
         (= @x5 (FStar.Sequence.Base.length @u0 @x2 @x3)))
        ;; def=FStar.Sequence.Base.fsti(415,21-415,73); use=FStar.Sequence.Base.fsti(415,21-415,73)
        (and
         ;; def=FStar.Sequence.Base.fsti(415,21-415,45); use=FStar.Sequence.Base.fsti(415,21-415,45)
         (= (FStar.Sequence.Base.take @u0 @x2 (FStar.Sequence.Base.append @u0 @x2 @x3 @x4) @x5) @x3)
         ;; def=FStar.Sequence.Base.fsti(415,49-415,73); use=FStar.Sequence.Base.fsti(415,49-415,73)
         (= (FStar.Sequence.Base.drop @u0 @x2 (FStar.Sequence.Base.append @u0 @x2 @x3 @x4) @x5) @x4)))
       :pattern
        ((FStar.Sequence.Base.take @u0 @x2 (FStar.Sequence.Base.append @u0 @x2 @x3 @x4) @x5))
       :pattern
        ((FStar.Sequence.Base.drop @u0 @x2 (FStar.Sequence.Base.append @u0 @x2 @x3 @x4) @x5))
       :qid equation_FStar.Sequence.Base.append_then_take_or_drop_fact.1)))
    :pattern ((FStar.Sequence.Base.append_then_take_or_drop_fact @u0 @x1))
    :qid equation_FStar.Sequence.Base.append_then_take_or_drop_fact))
  :named equation_FStar.Sequence.Base.append_then_take_or_drop_fact))
; Equation for FStar.Sequence.Base.build_contains_equiv_fact
;;; Fact-ids: Name FStar.Sequence.Base.build_contains_equiv_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(273,12-273,37); use=FStar.Sequence.Base.fsti(273,12-273,37)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.build_contains_equiv_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(274,2-275,56); use=FStar.Sequence.Base.fsti(274,2-275,56)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 @x1)
         (HasType @x4 @x1))
        ;; def=FStar.Sequence.Base.fsti(275,4-275,56); use=FStar.Sequence.Base.fsti(275,4-275,56)
        (iff
         ;; def=FStar.Sequence.Base.fsti(275,4-275,26); use=FStar.Sequence.Base.fsti(275,4-275,26)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(275,4-275,26); use=FStar.Sequence.Base.fsti(275,4-275,26)
          (FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.build @u0 @x1 @x2 @x3) @x4))
         ;; def=FStar.Sequence.Base.fsti(275,32-275,56); use=FStar.Sequence.Base.fsti(275,32-275,56)
         (or
          ;; def=FStar.Sequence.Base.fsti(275,33-275,39); use=FStar.Sequence.Base.fsti(275,33-275,39)
          (= @x3 @x4)
          ;; def=FStar.Sequence.Base.fsti(275,43-275,55); use=FStar.Sequence.Base.fsti(275,43-275,55)
          (Valid
           ;; def=FStar.Sequence.Base.fsti(275,43-275,55); use=FStar.Sequence.Base.fsti(275,43-275,55)
           (FStar.Sequence.Base.contains @u0 @x1 @x2 @x4)))))
       :pattern
        ((FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.build @u0 @x1 @x2 @x3) @x4))
       :qid equation_FStar.Sequence.Base.build_contains_equiv_fact.1)))
    :pattern ((FStar.Sequence.Base.build_contains_equiv_fact @u0))
    :qid equation_FStar.Sequence.Base.build_contains_equiv_fact))
  :named equation_FStar.Sequence.Base.build_contains_equiv_fact))
; Equation for FStar.Sequence.Base.build_increments_length_fact
;;; Fact-ids: Name FStar.Sequence.Base.build_increments_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(180,12-180,40); use=FStar.Sequence.Base.fsti(180,12-180,40)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.build_increments_length_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(181,2-182,37); use=FStar.Sequence.Base.fsti(181,2-182,37)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 @x1))
        ;; def=FStar.Sequence.Base.fsti(182,4-182,37); use=FStar.Sequence.Base.fsti(182,4-182,37)
        (=
         (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.build @u0 @x1 @x2 @x3))
         (Prims.op_Addition (BoxInt 1) (FStar.Sequence.Base.length @u0 @x1 @x2))))
       :pattern ((FStar.Sequence.Base.build @u0 @x1 @x2 @x3))
       :qid equation_FStar.Sequence.Base.build_increments_length_fact.1)))
    :pattern ((FStar.Sequence.Base.build_increments_length_fact @u0))
    :qid equation_FStar.Sequence.Base.build_increments_length_fact))
  :named equation_FStar.Sequence.Base.build_increments_length_fact))
; Equation for FStar.Sequence.Base.contains_iff_exists_index_fact
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(254,12-254,42); use=FStar.Sequence.Base.fsti(254,12-254,42)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.contains_iff_exists_index_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(255,2-256,91); use=FStar.Sequence.Base.fsti(255,2-256,91)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 @x1))
        ;; def=FStar.Sequence.Base.fsti(256,4-256,91); use=FStar.Sequence.Base.fsti(256,4-256,91)
        (iff
         ;; def=FStar.Sequence.Base.fsti(256,4-256,16); use=FStar.Sequence.Base.fsti(256,4-256,16)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(256,4-256,16); use=FStar.Sequence.Base.fsti(256,4-256,16)
          (FStar.Sequence.Base.contains @u0 @x1 @x2 @x3))
         ;; def=FStar.Sequence.Base.fsti(256,22-256,91); use=FStar.Sequence.Base.fsti(256,22-256,91)
         (exists ((@x4 Term))
          (! (and
            (HasType @x4 Prims.nat)
            ;; def=FStar.Sequence.Base.fsti(256,60-256,72); use=FStar.Sequence.Base.fsti(256,60-256,72)
            (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2)))
            ;; def=FStar.Sequence.Base.fsti(256,76-256,90); use=FStar.Sequence.Base.fsti(256,76-256,90)
            (= (FStar.Sequence.Base.index @u0 @x1 @x2 @x4) @x3))
           :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x4))
           :qid equation_FStar.Sequence.Base.contains_iff_exists_index_fact.2))))
       :pattern ((FStar.Sequence.Base.contains @u0 @x1 @x2 @x3))
       :qid equation_FStar.Sequence.Base.contains_iff_exists_index_fact.1)))
    :pattern ((FStar.Sequence.Base.contains_iff_exists_index_fact @u0))
    :qid equation_FStar.Sequence.Base.contains_iff_exists_index_fact))
  :named equation_FStar.Sequence.Base.contains_iff_exists_index_fact))
; Equation for FStar.Sequence.Base.drop_commutes_with_build_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(474,12-474,41); use=FStar.Sequence.Base.fsti(474,12-474,41)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (FStar.Sequence.Base.drop_commutes_with_build_fact @u0 @x1))
     ;; def=FStar.Sequence.Base.fsti(475,2-476,62); use=FStar.Sequence.Base.fsti(475,2-476,62)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_type @u0))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x4 @x2)
         (HasType @x5 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(476,4-476,17); use=FStar.Sequence.Base.fsti(476,4-476,17)
         (<= (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x2 @x3))))
        ;; def=FStar.Sequence.Base.fsti(476,22-476,62); use=FStar.Sequence.Base.fsti(476,22-476,62)
        (=
         (FStar.Sequence.Base.drop @u0 @x2 (FStar.Sequence.Base.build @u0 @x2 @x3 @x4) @x5)
         (FStar.Sequence.Base.build @u0 @x2 (FStar.Sequence.Base.drop @u0 @x2 @x3 @x5) @x4)))
       :pattern ((FStar.Sequence.Base.drop @u0 @x2 (FStar.Sequence.Base.build @u0 @x2 @x3 @x4) @x5))
       :qid equation_FStar.Sequence.Base.drop_commutes_with_build_fact.1)))
    :pattern ((FStar.Sequence.Base.drop_commutes_with_build_fact @u0 @x1))
    :qid equation_FStar.Sequence.Base.drop_commutes_with_build_fact))
  :named equation_FStar.Sequence.Base.drop_commutes_with_build_fact))
; Equation for FStar.Sequence.Base.drop_commutes_with_in_range_update_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(448,12-448,51); use=FStar.Sequence.Base.fsti(448,12-448,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (FStar.Sequence.Base.drop_commutes_with_in_range_update_fact @u0 @x1))
     ;; def=FStar.Sequence.Base.fsti(450,2-452,56); use=FStar.Sequence.Base.fsti(450,2-452,56)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_type @u0))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x4 Prims.nat)
         (HasType @x5 @x2)
         (HasType @x6 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x6 @x4))
         (BoxBool_proj_0 (Prims.op_LessThan @x4 (FStar.Sequence.Base.length @u0 @x2 @x3))))
        ;; def=FStar.Sequence.Base.fsti(452,4-452,56); use=FStar.Sequence.Base.fsti(452,4-452,56)
        (=
         (FStar.Sequence.Base.drop @u0 @x2 (FStar.Sequence.Base.update @u0 @x2 @x3 @x4 @x5) @x6)
         (FStar.Sequence.Base.update
          @u0
          @x2
          (FStar.Sequence.Base.drop @u0 @x2 @x3 @x6)
          (Prims.op_Subtraction @x4 @x6)
          @x5)))
       :pattern
        ((FStar.Sequence.Base.drop @u0 @x2 (FStar.Sequence.Base.update @u0 @x2 @x3 @x4 @x5) @x6))
       :qid equation_FStar.Sequence.Base.drop_commutes_with_in_range_update_fact.1)))
    :pattern ((FStar.Sequence.Base.drop_commutes_with_in_range_update_fact @u0 @x1))
    :qid equation_FStar.Sequence.Base.drop_commutes_with_in_range_update_fact))
  :named equation_FStar.Sequence.Base.drop_commutes_with_in_range_update_fact))
; Equation for FStar.Sequence.Base.drop_contains_equiv_exists_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(298,12-298,43); use=FStar.Sequence.Base.fsti(298,12-298,43)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.drop_contains_equiv_exists_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(299,2-301,83); use=FStar.Sequence.Base.fsti(299,2-301,83)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u0 @x1 @x2))
         (HasType @x4 @x1))
        ;; def=FStar.Sequence.Base.fsti(300,4-301,83); use=FStar.Sequence.Base.fsti(300,4-301,83)
        (iff
         ;; def=FStar.Sequence.Base.fsti(300,4-300,25); use=FStar.Sequence.Base.fsti(300,4-300,25)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(300,4-300,25); use=FStar.Sequence.Base.fsti(300,4-300,25)
          (FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3) @x4))
         ;; def=FStar.Sequence.Base.fsti(301,4-301,83); use=FStar.Sequence.Base.fsti(301,4-301,83)
         (exists ((@x5 Term))
          (! (and
            (HasType @x5 Prims.nat)
            (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x5))
            (BoxBool_proj_0 (Prims.op_LessThan @x5 (FStar.Sequence.Base.length @u0 @x1 @x2)))
            ;; def=FStar.Sequence.Base.fsti(301,68-301,82); use=FStar.Sequence.Base.fsti(301,68-301,82)
            (= (FStar.Sequence.Base.index @u0 @x1 @x2 @x5) @x4))
           :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x5))
           :qid equation_FStar.Sequence.Base.drop_contains_equiv_exists_fact.2))))
       :pattern
        ((FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3) @x4))
       :qid equation_FStar.Sequence.Base.drop_contains_equiv_exists_fact.1)))
    :pattern ((FStar.Sequence.Base.drop_contains_equiv_exists_fact @u0))
    :qid equation_FStar.Sequence.Base.drop_contains_equiv_exists_fact))
  :named equation_FStar.Sequence.Base.drop_contains_equiv_exists_fact))
; Equation for FStar.Sequence.Base.drop_ignores_out_of_range_update_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(462,12-462,49); use=FStar.Sequence.Base.fsti(462,12-462,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (FStar.Sequence.Base.drop_ignores_out_of_range_update_fact @u0 @x1))
     ;; def=FStar.Sequence.Base.fsti(463,2-465,37); use=FStar.Sequence.Base.fsti(463,2-465,37)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_type @u0))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x4 Prims.nat)
         (HasType @x5 @x2)
         (HasType @x6 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThan @x4 @x6))
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x6 (FStar.Sequence.Base.length @u0 @x2 @x3))))
        ;; def=FStar.Sequence.Base.fsti(465,4-465,37); use=FStar.Sequence.Base.fsti(465,4-465,37)
        (=
         (FStar.Sequence.Base.drop @u0 @x2 (FStar.Sequence.Base.update @u0 @x2 @x3 @x4 @x5) @x6)
         (FStar.Sequence.Base.drop @u0 @x2 @x3 @x6)))
       :pattern
        ((FStar.Sequence.Base.drop @u0 @x2 (FStar.Sequence.Base.update @u0 @x2 @x3 @x4 @x5) @x6))
       :qid equation_FStar.Sequence.Base.drop_ignores_out_of_range_update_fact.1)))
    :pattern ((FStar.Sequence.Base.drop_ignores_out_of_range_update_fact @u0 @x1))
    :qid equation_FStar.Sequence.Base.drop_ignores_out_of_range_update_fact))
  :named equation_FStar.Sequence.Base.drop_ignores_out_of_range_update_fact))
; Equation for FStar.Sequence.Base.drop_index_offset_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_index_offset_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(397,12-397,34); use=FStar.Sequence.Base.fsti(397,12-397,34)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (FStar.Sequence.Base.drop_index_offset_fact @u0 @x1))
     ;; def=FStar.Sequence.Base.fsti(398,2-400,68); use=FStar.Sequence.Base.fsti(398,2-400,68)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_type @u0))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x4 Prims.nat)
         (HasType @x5 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x4 @x5))
         (BoxBool_proj_0 (Prims.op_LessThan @x5 (FStar.Sequence.Base.length @u0 @x2 @x3))))
        ;; def=FStar.Sequence.Base.fsti(400,31-400,68); use=FStar.Sequence.Base.fsti(400,31-400,68)
        (=
         (FStar.Sequence.Base.index
          @u0
          @x2
          (FStar.Sequence.Base.drop @u0 @x2 @x3 @x4)
          (Prims.op_Subtraction @x5 @x4))
         (FStar.Sequence.Base.index @u0 @x2 @x3 @x5)))
       :pattern
        ((FStar.Sequence.Base.index @u0 @x2 @x3 @x5) (FStar.Sequence.Base.drop @u0 @x2 @x3 @x4))
       :qid equation_FStar.Sequence.Base.drop_index_offset_fact.1)))
    :pattern ((FStar.Sequence.Base.drop_index_offset_fact @u0 @x1))
    :qid equation_FStar.Sequence.Base.drop_index_offset_fact))
  :named equation_FStar.Sequence.Base.drop_index_offset_fact))
; Equation for FStar.Sequence.Base.drop_length_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(371,12-371,28); use=FStar.Sequence.Base.fsti(371,12-371,28)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.drop_length_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(372,2-374,54); use=FStar.Sequence.Base.fsti(372,2-374,54)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(374,4-374,17); use=FStar.Sequence.Base.fsti(374,4-374,17)
         (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(374,22-374,54); use=FStar.Sequence.Base.fsti(374,22-374,54)
        (=
         (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3))
         (Prims.op_Subtraction (FStar.Sequence.Base.length @u0 @x1 @x2) @x3)))
       :pattern ((FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3)))
       :qid equation_FStar.Sequence.Base.drop_length_fact.1)))
    :pattern ((FStar.Sequence.Base.drop_length_fact @u0))
    :qid equation_FStar.Sequence.Base.drop_length_fact))
  :named equation_FStar.Sequence.Base.drop_length_fact))
; Equation for FStar.Sequence.Base.drop_ranks_less_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(499,12-499,32); use=FStar.Sequence.Base.fsti(499,12-499,32)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.drop_ranks_less_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(500,2-501,56); use=FStar.Sequence.Base.fsti(500,2-501,56)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThan (BoxInt 0) @x3))
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(501,31-501,56); use=FStar.Sequence.Base.fsti(501,31-501,56)
        (Valid
         ;; def=FStar.Sequence.Base.fsti(501,31-501,56); use=FStar.Sequence.Base.fsti(501,31-501,56)
         (Prims.precedes
          @u0
          @u0
          (FStar.Sequence.Base.seq @u0 @x1)
          (FStar.Sequence.Base.seq @u0 @x1)
          (FStar.Sequence.Base.rank
           @u0
           (FStar.Sequence.Base.seq @u0 @x1)
           (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3))
          (FStar.Sequence.Base.rank @u0 (FStar.Sequence.Base.seq @u0 @x1) @x2))))
       :pattern
        ((FStar.Sequence.Base.rank
          @u0
          (FStar.Sequence.Base.seq @u0 @x1)
          (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3)))
       :qid equation_FStar.Sequence.Base.drop_ranks_less_fact.1)))
    :pattern ((FStar.Sequence.Base.drop_ranks_less_fact @u0))
    :qid equation_FStar.Sequence.Base.drop_ranks_less_fact))
  :named equation_FStar.Sequence.Base.drop_ranks_less_fact))
; Equation for FStar.Sequence.Base.drop_then_drop_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_then_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(555,12-555,31); use=FStar.Sequence.Base.fsti(555,12-555,31)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (FStar.Sequence.Base.drop_then_drop_fact @u0 @x1))
     ;; def=FStar.Sequence.Base.fsti(556,2-557,61); use=FStar.Sequence.Base.fsti(556,2-557,61)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_type @u0))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x4 Prims.nat)
         (HasType @x5 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(557,4-557,21); use=FStar.Sequence.Base.fsti(557,4-557,21)
         (<=
          (BoxInt_proj_0 (Prims.op_Addition @x4 @x5))
          (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x2 @x3))))
        ;; def=FStar.Sequence.Base.fsti(557,26-557,61); use=FStar.Sequence.Base.fsti(557,26-557,61)
        (=
         (FStar.Sequence.Base.drop @u0 @x2 (FStar.Sequence.Base.drop @u0 @x2 @x3 @x4) @x5)
         (FStar.Sequence.Base.drop @u0 @x2 @x3 (Prims.op_Addition @x4 @x5))))
       :pattern ((FStar.Sequence.Base.drop @u0 @x2 (FStar.Sequence.Base.drop @u0 @x2 @x3 @x4) @x5))
       :qid equation_FStar.Sequence.Base.drop_then_drop_fact.1)))
    :pattern ((FStar.Sequence.Base.drop_then_drop_fact @u0 @x1))
    :qid equation_FStar.Sequence.Base.drop_then_drop_fact))
  :named equation_FStar.Sequence.Base.drop_then_drop_fact))
; Equation for FStar.Sequence.Base.drop_zero_fact
;;; Fact-ids: Name FStar.Sequence.Base.drop_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(536,12-536,26); use=FStar.Sequence.Base.fsti(536,12-536,26)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.drop_zero_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(537,2-538,27); use=FStar.Sequence.Base.fsti(537,2-538,27)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(538,4-538,9); use=FStar.Sequence.Base.fsti(538,4-538,9)
         (= @x3 (BoxInt 0)))
        ;; def=FStar.Sequence.Base.fsti(538,14-538,27); use=FStar.Sequence.Base.fsti(538,14-538,27)
        (= (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3) @x2))
       :pattern ((FStar.Sequence.Base.drop @u0 @x1 @x2 @x3))
       :qid equation_FStar.Sequence.Base.drop_zero_fact.1)))
    :pattern ((FStar.Sequence.Base.drop_zero_fact @u0))
    :qid equation_FStar.Sequence.Base.drop_zero_fact))
  :named equation_FStar.Sequence.Base.drop_zero_fact))
; Equation for FStar.Sequence.Base.element_ranks_less_fact
;;; Fact-ids: Name FStar.Sequence.Base.element_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(489,12-489,35); use=FStar.Sequence.Base.fsti(489,12-489,35)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.element_ranks_less_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(490,2-491,47); use=FStar.Sequence.Base.fsti(490,2-491,47)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(491,4-491,16); use=FStar.Sequence.Base.fsti(491,4-491,16)
         (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(491,21-491,47); use=FStar.Sequence.Base.fsti(491,21-491,47)
        (Valid
         ;; def=FStar.Sequence.Base.fsti(491,21-491,47); use=FStar.Sequence.Base.fsti(491,21-491,47)
         (Prims.precedes
          @u0
          @u0
          @x1
          (FStar.Sequence.Base.seq @u0 @x1)
          (FStar.Sequence.Base.rank @u0 @x1 (FStar.Sequence.Base.index @u0 @x1 @x2 @x3))
          (FStar.Sequence.Base.rank @u0 (FStar.Sequence.Base.seq @u0 @x1) @x2))))
       :pattern ((FStar.Sequence.Base.rank @u0 @x1 (FStar.Sequence.Base.index @u0 @x1 @x2 @x3)))
       :qid equation_FStar.Sequence.Base.element_ranks_less_fact.1)))
    :pattern ((FStar.Sequence.Base.element_ranks_less_fact @u0))
    :qid equation_FStar.Sequence.Base.element_ranks_less_fact))
  :named equation_FStar.Sequence.Base.element_ranks_less_fact))
; Equation for FStar.Sequence.Base.empty_doesnt_contain_anything_fact
;;; Fact-ids: Name FStar.Sequence.Base.empty_doesnt_contain_anything_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(264,12-264,46); use=FStar.Sequence.Base.fsti(264,12-264,46)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.empty_doesnt_contain_anything_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(265,2-265,79); use=FStar.Sequence.Base.fsti(265,2-265,79)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
        ;; def=FStar.Sequence.Base.fsti(265,60-265,79); use=FStar.Sequence.Base.fsti(265,60-265,79)
        (not
         ;; def=FStar.Sequence.Base.fsti(265,61-265,79); use=FStar.Sequence.Base.fsti(265,61-265,79)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(265,61-265,79); use=FStar.Sequence.Base.fsti(265,61-265,79)
          (FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.empty @u0 @x1) @x2))))
       :pattern ((FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.empty @u0 @x1) @x2))
       :qid equation_FStar.Sequence.Base.empty_doesnt_contain_anything_fact.1)))
    :pattern ((FStar.Sequence.Base.empty_doesnt_contain_anything_fact @u0))
    :qid equation_FStar.Sequence.Base.empty_doesnt_contain_anything_fact))
  :named equation_FStar.Sequence.Base.empty_doesnt_contain_anything_fact))
; Equation for FStar.Sequence.Base.equal_def_fact
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(311,12-311,26); use=FStar.Sequence.Base.fsti(311,12-311,26)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.equal_def_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(312,2-316,60); use=FStar.Sequence.Base.fsti(312,2-316,60)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1)))
        ;; def=FStar.Sequence.Base.fsti(313,4-316,60); use=FStar.Sequence.Base.fsti(313,4-316,60)
        (iff
         ;; def=FStar.Sequence.Base.fsti(313,4-313,15); use=FStar.Sequence.Base.fsti(313,4-313,15)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(313,4-313,15); use=FStar.Sequence.Base.fsti(313,4-313,15)
          (FStar.Sequence.Base.equal @u0 @x1 @x2 @x3))
         ;; def=FStar.Sequence.Base.fsti(314,4-316,60); use=FStar.Sequence.Base.fsti(314,4-316,60)
         (and
          ;; def=FStar.Sequence.Base.fsti(314,4-314,26); use=FStar.Sequence.Base.fsti(314,4-314,26)
          (= (FStar.Sequence.Base.length @u0 @x1 @x2) (FStar.Sequence.Base.length @u0 @x1 @x3))
          ;; def=FStar.Sequence.Base.fsti(315,6-316,60); use=FStar.Sequence.Base.fsti(315,6-316,60)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Tm_refine_221b0a3a230a2592e694ffc5985b3be4 @u0 @x1 @x3 @x2))
              (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) @x4))
              (BoxBool_proj_0 (Prims.op_LessThan @x4 (FStar.Sequence.Base.length @u0 @x1 @x2))))
             ;; def=FStar.Sequence.Base.fsti(316,35-316,59); use=FStar.Sequence.Base.fsti(316,35-316,59)
             (=
              (FStar.Sequence.Base.index @u0 @x1 @x2 @x4)
              (FStar.Sequence.Base.index @u0 @x1 @x3 @x4)))
            :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x4))
            :pattern ((FStar.Sequence.Base.index @u0 @x1 @x3 @x4))
            :qid equation_FStar.Sequence.Base.equal_def_fact.2)))))
       :pattern ((FStar.Sequence.Base.equal @u0 @x1 @x2 @x3))
       :qid equation_FStar.Sequence.Base.equal_def_fact.1)))
    :pattern ((FStar.Sequence.Base.equal_def_fact @u0))
    :qid equation_FStar.Sequence.Base.equal_def_fact))
  :named equation_FStar.Sequence.Base.equal_def_fact))
; Equation for FStar.Sequence.Base.extensionality_fact
;;; Fact-ids: Name FStar.Sequence.Base.extensionality_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(323,12-323,31); use=FStar.Sequence.Base.fsti(323,12-323,31)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.extensionality_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(324,2-325,24); use=FStar.Sequence.Base.fsti(324,2-325,24)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1))
         ;; def=FStar.Sequence.Base.fsti(325,4-325,13); use=FStar.Sequence.Base.fsti(325,4-325,13)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(325,4-325,13); use=FStar.Sequence.Base.fsti(325,4-325,13)
          (FStar.Sequence.Base.equal @u0 @x1 @x2 @x3)))
        ;; def=FStar.Sequence.Base.fsti(325,18-325,24); use=FStar.Sequence.Base.fsti(325,18-325,24)
        (= @x2 @x3))
       :pattern ((FStar.Sequence.Base.equal @u0 @x1 @x2 @x3))
       :qid equation_FStar.Sequence.Base.extensionality_fact.1)))
    :pattern ((FStar.Sequence.Base.extensionality_fact @u0))
    :qid equation_FStar.Sequence.Base.extensionality_fact))
  :named equation_FStar.Sequence.Base.extensionality_fact))
; Equation for FStar.Sequence.Base.index_after_append_fact
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(219,12-219,35); use=FStar.Sequence.Base.fsti(219,12-219,35)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (FStar.Sequence.Base.index_after_append_fact @u0 @x1))
     ;; def=FStar.Sequence.Base.fsti(220,2-223,78); use=FStar.Sequence.Base.fsti(220,2-223,78)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_type @u0))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x4 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x5 (Tm_refine_ab942e165deda51058c658372e5bc9fd @u0 @x2 @x3 @x4)))
        ;; def=FStar.Sequence.Base.fsti(222,6-223,78); use=FStar.Sequence.Base.fsti(222,6-223,78)
        (and
         ;; def=FStar.Sequence.Base.fsti(222,6-222,62); use=FStar.Sequence.Base.fsti(222,6-222,62)
         (implies
          ;; def=FStar.Sequence.Base.fsti(222,7-222,20); use=FStar.Sequence.Base.fsti(222,7-222,20)
          (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x2 @x3)))
          ;; def=FStar.Sequence.Base.fsti(222,25-222,61); use=FStar.Sequence.Base.fsti(222,25-222,61)
          (=
           (FStar.Sequence.Base.index @u0 @x2 (FStar.Sequence.Base.append @u0 @x2 @x3 @x4) @x5)
           (FStar.Sequence.Base.index @u0 @x2 @x3 @x5)))
         ;; def=FStar.Sequence.Base.fsti(223,7-223,78); use=FStar.Sequence.Base.fsti(223,7-223,78)
         (implies
          ;; def=FStar.Sequence.Base.fsti(223,8-223,22); use=FStar.Sequence.Base.fsti(223,8-223,22)
          (<= (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x2 @x3)) (BoxInt_proj_0 @x5))
          ;; def=FStar.Sequence.Base.fsti(223,27-223,77); use=FStar.Sequence.Base.fsti(223,27-223,77)
          (=
           (FStar.Sequence.Base.index @u0 @x2 (FStar.Sequence.Base.append @u0 @x2 @x3 @x4) @x5)
           (FStar.Sequence.Base.index
            @u0
            @x2
            @x4
            (Prims.op_Subtraction @x5 (FStar.Sequence.Base.length @u0 @x2 @x3)))))))
       :pattern
        ((FStar.Sequence.Base.index @u0 @x2 (FStar.Sequence.Base.append @u0 @x2 @x3 @x4) @x5))
       :qid equation_FStar.Sequence.Base.index_after_append_fact.1)))
    :pattern ((FStar.Sequence.Base.index_after_append_fact @u0 @x1))
    :qid equation_FStar.Sequence.Base.index_after_append_fact))
  :named equation_FStar.Sequence.Base.index_after_append_fact))
; Equation for FStar.Sequence.Base.index_into_build_fact
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(190,12-190,33); use=FStar.Sequence.Base.fsti(190,12-190,33)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (FStar.Sequence.Base.index_into_build_fact @u0 @x1))
     ;; def=FStar.Sequence.Base.fsti(191,2-194,59); use=FStar.Sequence.Base.fsti(191,2-194,59)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_type @u0))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x4 @x2)
         (HasType @x5 (Tm_refine_a469932a9415ae1262add82d475afe2e @u0 @x2 @x3 @x4)))
        ;; def=FStar.Sequence.Base.fsti(193,6-194,59); use=FStar.Sequence.Base.fsti(193,6-194,59)
        (and
         ;; def=FStar.Sequence.Base.fsti(193,6-193,49); use=FStar.Sequence.Base.fsti(193,6-193,49)
         (implies
          ;; def=FStar.Sequence.Base.fsti(193,7-193,19); use=FStar.Sequence.Base.fsti(193,7-193,19)
          (= @x5 (FStar.Sequence.Base.length @u0 @x2 @x3))
          ;; def=FStar.Sequence.Base.fsti(193,24-193,48); use=FStar.Sequence.Base.fsti(193,24-193,48)
          (= (FStar.Sequence.Base.index @u0 @x2 (FStar.Sequence.Base.build @u0 @x2 @x3 @x4) @x5) @x4))
         ;; def=FStar.Sequence.Base.fsti(194,7-194,59); use=FStar.Sequence.Base.fsti(194,7-194,59)
         (implies
          ;; def=FStar.Sequence.Base.fsti(194,8-194,21); use=FStar.Sequence.Base.fsti(194,8-194,21)
          (not (= @x5 (FStar.Sequence.Base.length @u0 @x2 @x3)))
          ;; def=FStar.Sequence.Base.fsti(194,26-194,58); use=FStar.Sequence.Base.fsti(194,26-194,58)
          (=
           (FStar.Sequence.Base.index @u0 @x2 (FStar.Sequence.Base.build @u0 @x2 @x3 @x4) @x5)
           (FStar.Sequence.Base.index @u0 @x2 @x3 @x5)))))
       :pattern
        ((FStar.Sequence.Base.index @u0 @x2 (FStar.Sequence.Base.build @u0 @x2 @x3 @x4) @x5))
       :qid equation_FStar.Sequence.Base.index_into_build_fact.1)))
    :pattern ((FStar.Sequence.Base.index_into_build_fact @u0 @x1))
    :qid equation_FStar.Sequence.Base.index_into_build_fact))
  :named equation_FStar.Sequence.Base.index_into_build_fact))
; Equation for FStar.Sequence.Base.index_into_drop_fact
;;; Fact-ids: Name FStar.Sequence.Base.index_into_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(384,12-384,32); use=FStar.Sequence.Base.fsti(384,12-384,32)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (FStar.Sequence.Base.index_into_drop_fact @u0 @x1))
     ;; def=FStar.Sequence.Base.fsti(385,2-387,62); use=FStar.Sequence.Base.fsti(385,2-387,62)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_type @u0))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x4 Prims.nat)
         (HasType @x5 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(387,4-387,20); use=FStar.Sequence.Base.fsti(387,4-387,20)
         (<
          (BoxInt_proj_0 @x5)
          (BoxInt_proj_0 (Prims.op_Subtraction (FStar.Sequence.Base.length @u0 @x2 @x3) @x4))))
        ;; def=FStar.Sequence.Base.fsti(387,25-387,62); use=FStar.Sequence.Base.fsti(387,25-387,62)
        (=
         (FStar.Sequence.Base.index @u0 @x2 (FStar.Sequence.Base.drop @u0 @x2 @x3 @x4) @x5)
         (FStar.Sequence.Base.index @u0 @x2 @x3 (Prims.op_Addition @x5 @x4))))
       :pattern ((FStar.Sequence.Base.index @u0 @x2 (FStar.Sequence.Base.drop @u0 @x2 @x3 @x4) @x5))
       :qid equation_FStar.Sequence.Base.index_into_drop_fact.1)))
    :pattern ((FStar.Sequence.Base.index_into_drop_fact @u0 @x1))
    :qid equation_FStar.Sequence.Base.index_into_drop_fact))
  :named equation_FStar.Sequence.Base.index_into_drop_fact))
; Equation for FStar.Sequence.Base.index_into_singleton_fact
;;; Fact-ids: Name FStar.Sequence.Base.index_into_singleton_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(209,12-209,37); use=FStar.Sequence.Base.fsti(209,12-209,37)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (FStar.Sequence.Base.index_into_singleton_fact @u0 @x1))
     ;; def=FStar.Sequence.Base.fsti(210,2-211,31); use=FStar.Sequence.Base.fsti(210,2-211,31)
     (forall ((@x2 Term) (@x3 Term))
      (! (implies
        (and (HasType @x2 (Tm_type @u0)) (HasType @x3 @x2))
        ;; def=FStar.Sequence.Base.fsti(211,5-211,31); use=FStar.Sequence.Base.fsti(211,5-211,31)
        (=
         (FStar.Sequence.Base.index @u0 @x2 (FStar.Sequence.Base.singleton @u0 @x2 @x3) (BoxInt 0))
         @x3))
       :pattern
        ((FStar.Sequence.Base.index @u0 @x2 (FStar.Sequence.Base.singleton @u0 @x2 @x3) (BoxInt 0)))
       :qid equation_FStar.Sequence.Base.index_into_singleton_fact.1)))
    :pattern ((FStar.Sequence.Base.index_into_singleton_fact @u0 @x1))
    :qid equation_FStar.Sequence.Base.index_into_singleton_fact))
  :named equation_FStar.Sequence.Base.index_into_singleton_fact))
; Equation for FStar.Sequence.Base.index_into_take_fact
;;; Fact-ids: Name FStar.Sequence.Base.index_into_take_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(361,12-361,32); use=FStar.Sequence.Base.fsti(361,12-361,32)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (FStar.Sequence.Base.index_into_take_fact @u0 @x1))
     ;; def=FStar.Sequence.Base.fsti(362,2-364,62); use=FStar.Sequence.Base.fsti(362,2-364,62)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_type @u0))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x4 Prims.nat)
         (HasType @x5 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThan @x5 @x4))
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x4 (FStar.Sequence.Base.length @u0 @x2 @x3))))
        ;; def=FStar.Sequence.Base.fsti(364,31-364,62); use=FStar.Sequence.Base.fsti(364,31-364,62)
        (=
         (FStar.Sequence.Base.index @u0 @x2 (FStar.Sequence.Base.take @u0 @x2 @x3 @x4) @x5)
         (FStar.Sequence.Base.index @u0 @x2 @x3 @x5)))
       :pattern ((FStar.Sequence.Base.index @u0 @x2 (FStar.Sequence.Base.take @u0 @x2 @x3 @x4) @x5))
       :pattern
        ((FStar.Sequence.Base.index @u0 @x2 @x3 @x5) (FStar.Sequence.Base.take @u0 @x2 @x3 @x4))
       :qid equation_FStar.Sequence.Base.index_into_take_fact.1)))
    :pattern ((FStar.Sequence.Base.index_into_take_fact @u0 @x1))
    :qid equation_FStar.Sequence.Base.index_into_take_fact))
  :named equation_FStar.Sequence.Base.index_into_take_fact))
; Equation for FStar.Sequence.Base.is_prefix_def_fact
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(336,12-336,30); use=FStar.Sequence.Base.fsti(336,12-336,30)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.is_prefix_def_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(337,2-341,52); use=FStar.Sequence.Base.fsti(337,2-341,52)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1)))
        ;; def=FStar.Sequence.Base.fsti(338,4-341,52); use=FStar.Sequence.Base.fsti(338,4-341,52)
        (iff
         ;; def=FStar.Sequence.Base.fsti(338,4-338,19); use=FStar.Sequence.Base.fsti(338,4-338,19)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(338,4-338,19); use=FStar.Sequence.Base.fsti(338,4-338,19)
          (FStar.Sequence.Base.is_prefix @u0 @x1 @x2 @x3))
         ;; def=FStar.Sequence.Base.fsti(339,6-341,52); use=FStar.Sequence.Base.fsti(339,6-341,52)
         (and
          ;; def=FStar.Sequence.Base.fsti(339,6-339,28); use=FStar.Sequence.Base.fsti(339,6-339,28)
          (<=
           (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))
           (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x3)))
          ;; def=FStar.Sequence.Base.fsti(340,7-341,52); use=FStar.Sequence.Base.fsti(340,7-341,52)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.nat)
              ;; def=FStar.Sequence.Base.fsti(341,9-341,22); use=FStar.Sequence.Base.fsti(341,9-341,22)
              (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
             ;; def=FStar.Sequence.Base.fsti(341,27-341,51); use=FStar.Sequence.Base.fsti(341,27-341,51)
             (=
              (FStar.Sequence.Base.index @u0 @x1 @x2 @x4)
              (FStar.Sequence.Base.index @u0 @x1 @x3 @x4)))
            :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x4))
            :pattern ((FStar.Sequence.Base.index @u0 @x1 @x3 @x4))
            :qid equation_FStar.Sequence.Base.is_prefix_def_fact.2)))))
       :pattern ((FStar.Sequence.Base.is_prefix @u0 @x1 @x2 @x3))
       :qid equation_FStar.Sequence.Base.is_prefix_def_fact.1)))
    :pattern ((FStar.Sequence.Base.is_prefix_def_fact @u0))
    :qid equation_FStar.Sequence.Base.is_prefix_def_fact))
  :named equation_FStar.Sequence.Base.is_prefix_def_fact))
; Equation for FStar.Sequence.Base.length_of_empty_is_zero_fact
;;; Fact-ids: Name FStar.Sequence.Base.length_of_empty_is_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(156,12-156,40); use=FStar.Sequence.Base.fsti(156,12-156,40)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.length_of_empty_is_zero_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(157,2-157,67); use=FStar.Sequence.Base.fsti(157,2-157,67)
     (forall ((@x1 Term))
      (! (implies
        (HasType @x1 (Tm_type @u0))
        ;; def=FStar.Sequence.Base.fsti(157,45-157,67); use=FStar.Sequence.Base.fsti(157,45-157,67)
        (= (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.empty @u0 @x1)) (BoxInt 0)))
       :pattern ((FStar.Sequence.Base.empty @u0 @x1))
       :qid equation_FStar.Sequence.Base.length_of_empty_is_zero_fact.1)))
    :pattern ((FStar.Sequence.Base.length_of_empty_is_zero_fact @u0))
    :qid equation_FStar.Sequence.Base.length_of_empty_is_zero_fact))
  :named equation_FStar.Sequence.Base.length_of_empty_is_zero_fact))
; Equation for FStar.Sequence.Base.length_zero_implies_empty_fact
;;; Fact-ids: Name FStar.Sequence.Base.length_zero_implies_empty_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(164,12-164,42); use=FStar.Sequence.Base.fsti(164,12-164,42)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.length_zero_implies_empty_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(165,2-165,83); use=FStar.Sequence.Base.fsti(165,2-165,83)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         ;; def=FStar.Sequence.Base.fsti(165,56-165,68); use=FStar.Sequence.Base.fsti(165,56-165,68)
         (= (FStar.Sequence.Base.length @u0 @x1 @x2) (BoxInt 0)))
        ;; def=FStar.Sequence.Base.fsti(165,73-165,83); use=FStar.Sequence.Base.fsti(165,73-165,83)
        (= @x2 (FStar.Sequence.Base.empty @u0 @x1)))
       :pattern ((FStar.Sequence.Base.length @u0 @x1 @x2))
       :qid equation_FStar.Sequence.Base.length_zero_implies_empty_fact.1)))
    :pattern ((FStar.Sequence.Base.length_zero_implies_empty_fact @u0))
    :qid equation_FStar.Sequence.Base.length_zero_implies_empty_fact))
  :named equation_FStar.Sequence.Base.length_zero_implies_empty_fact))
; Equation for FStar.Sequence.Base.rank_def_fact
;;; Fact-ids: Name FStar.Sequence.Base.rank_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(480,12-480,25); use=FStar.Sequence.Base.fsti(480,12-480,25)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.rank_def_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(481,2-481,61); use=FStar.Sequence.Base.fsti(481,2-481,61)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
        ;; def=FStar.Sequence.Base.fsti(481,50-481,61); use=FStar.Sequence.Base.fsti(481,50-481,61)
        (= (FStar.Sequence.Base.rank @u0 @x1 @x2) @x2))
       :pattern ((FStar.Sequence.Base.rank @u0 @x1 @x2))
       :qid equation_FStar.Sequence.Base.rank_def_fact.1)))
    :pattern ((FStar.Sequence.Base.rank_def_fact @u0))
    :qid equation_FStar.Sequence.Base.rank_def_fact))
  :named equation_FStar.Sequence.Base.rank_def_fact))
; Equation for FStar.Sequence.Base.singleton_length_one_fact
;;; Fact-ids: Name FStar.Sequence.Base.singleton_length_one_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(171,12-171,37); use=FStar.Sequence.Base.fsti(171,12-171,37)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.singleton_length_one_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(172,2-172,88); use=FStar.Sequence.Base.fsti(172,2-172,88)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
        ;; def=FStar.Sequence.Base.fsti(172,64-172,88); use=FStar.Sequence.Base.fsti(172,64-172,88)
        (=
         (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.singleton @u0 @x1 @x2))
         (BoxInt 1)))
       :pattern ((FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.singleton @u0 @x1 @x2)))
       :qid equation_FStar.Sequence.Base.singleton_length_one_fact.1)))
    :pattern ((FStar.Sequence.Base.singleton_length_one_fact @u0))
    :qid equation_FStar.Sequence.Base.singleton_length_one_fact))
  :named equation_FStar.Sequence.Base.singleton_length_one_fact))
; Equation for FStar.Sequence.Base.take_commutes_with_in_range_update_fact
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(424,12-424,51); use=FStar.Sequence.Base.fsti(424,12-424,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (FStar.Sequence.Base.take_commutes_with_in_range_update_fact @u0 @x1))
     ;; def=FStar.Sequence.Base.fsti(426,2-428,50); use=FStar.Sequence.Base.fsti(426,2-428,50)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_type @u0))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x4 Prims.nat)
         (HasType @x5 @x2)
         (HasType @x6 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThan @x4 @x6))
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x6 (FStar.Sequence.Base.length @u0 @x2 @x3))))
        ;; def=FStar.Sequence.Base.fsti(428,4-428,50); use=FStar.Sequence.Base.fsti(428,4-428,50)
        (=
         (FStar.Sequence.Base.take @u0 @x2 (FStar.Sequence.Base.update @u0 @x2 @x3 @x4 @x5) @x6)
         (FStar.Sequence.Base.update @u0 @x2 (FStar.Sequence.Base.take @u0 @x2 @x3 @x6) @x4 @x5)))
       :pattern
        ((FStar.Sequence.Base.take @u0 @x2 (FStar.Sequence.Base.update @u0 @x2 @x3 @x4 @x5) @x6))
       :qid equation_FStar.Sequence.Base.take_commutes_with_in_range_update_fact.1)))
    :pattern ((FStar.Sequence.Base.take_commutes_with_in_range_update_fact @u0 @x1))
    :qid equation_FStar.Sequence.Base.take_commutes_with_in_range_update_fact))
  :named equation_FStar.Sequence.Base.take_commutes_with_in_range_update_fact))
; Equation for FStar.Sequence.Base.take_contains_equiv_exists_fact
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(285,12-285,43); use=FStar.Sequence.Base.fsti(285,12-285,43)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.take_contains_equiv_exists_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(286,2-288,82); use=FStar.Sequence.Base.fsti(286,2-288,82)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u0 @x1 @x2))
         (HasType @x4 @x1))
        ;; def=FStar.Sequence.Base.fsti(287,4-288,82); use=FStar.Sequence.Base.fsti(287,4-288,82)
        (iff
         ;; def=FStar.Sequence.Base.fsti(287,4-287,25); use=FStar.Sequence.Base.fsti(287,4-287,25)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(287,4-287,25); use=FStar.Sequence.Base.fsti(287,4-287,25)
          (FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3) @x4))
         ;; def=FStar.Sequence.Base.fsti(288,4-288,82); use=FStar.Sequence.Base.fsti(288,4-288,82)
         (exists ((@x5 Term))
          (! (and
            (HasType @x5 Prims.nat)
            ;; def=FStar.Sequence.Base.fsti(288,42-288,47); use=FStar.Sequence.Base.fsti(288,42-288,47)
            (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 @x3))
            ;; def=FStar.Sequence.Base.fsti(288,51-288,63); use=FStar.Sequence.Base.fsti(288,51-288,63)
            (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2)))
            ;; def=FStar.Sequence.Base.fsti(288,67-288,81); use=FStar.Sequence.Base.fsti(288,67-288,81)
            (= (FStar.Sequence.Base.index @u0 @x1 @x2 @x5) @x4))
           :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x5))
           :qid equation_FStar.Sequence.Base.take_contains_equiv_exists_fact.2))))
       :pattern
        ((FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3) @x4))
       :qid equation_FStar.Sequence.Base.take_contains_equiv_exists_fact.1)))
    :pattern ((FStar.Sequence.Base.take_contains_equiv_exists_fact @u0))
    :qid equation_FStar.Sequence.Base.take_contains_equiv_exists_fact))
  :named equation_FStar.Sequence.Base.take_contains_equiv_exists_fact))
; Equation for FStar.Sequence.Base.take_ignores_out_of_range_update_fact
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(436,12-436,49); use=FStar.Sequence.Base.fsti(436,12-436,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (Valid (FStar.Sequence.Base.take_ignores_out_of_range_update_fact @u0 @x1))
     ;; def=FStar.Sequence.Base.fsti(437,2-439,37); use=FStar.Sequence.Base.fsti(437,2-439,37)
     (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
      (! (implies
        (and
         (HasType @x2 (Tm_type @u0))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x2))
         (HasType @x4 Prims.nat)
         (HasType @x5 @x2)
         (HasType @x6 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x6 @x4))
         (BoxBool_proj_0 (Prims.op_LessThan @x4 (FStar.Sequence.Base.length @u0 @x2 @x3))))
        ;; def=FStar.Sequence.Base.fsti(439,4-439,37); use=FStar.Sequence.Base.fsti(439,4-439,37)
        (=
         (FStar.Sequence.Base.take @u0 @x2 (FStar.Sequence.Base.update @u0 @x2 @x3 @x4 @x5) @x6)
         (FStar.Sequence.Base.take @u0 @x2 @x3 @x6)))
       :pattern
        ((FStar.Sequence.Base.take @u0 @x2 (FStar.Sequence.Base.update @u0 @x2 @x3 @x4 @x5) @x6))
       :qid equation_FStar.Sequence.Base.take_ignores_out_of_range_update_fact.1)))
    :pattern ((FStar.Sequence.Base.take_ignores_out_of_range_update_fact @u0 @x1))
    :qid equation_FStar.Sequence.Base.take_ignores_out_of_range_update_fact))
  :named equation_FStar.Sequence.Base.take_ignores_out_of_range_update_fact))
; Equation for FStar.Sequence.Base.take_length_fact
;;; Fact-ids: Name FStar.Sequence.Base.take_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(348,12-348,28); use=FStar.Sequence.Base.fsti(348,12-348,28)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.take_length_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(349,2-350,43); use=FStar.Sequence.Base.fsti(349,2-350,43)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(350,4-350,17); use=FStar.Sequence.Base.fsti(350,4-350,17)
         (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(350,22-350,43); use=FStar.Sequence.Base.fsti(350,22-350,43)
        (= (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3)) @x3))
       :pattern ((FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3)))
       :qid equation_FStar.Sequence.Base.take_length_fact.1)))
    :pattern ((FStar.Sequence.Base.take_length_fact @u0))
    :qid equation_FStar.Sequence.Base.take_length_fact))
  :named equation_FStar.Sequence.Base.take_length_fact))
; Equation for FStar.Sequence.Base.take_ranks_less_fact
;;; Fact-ids: Name FStar.Sequence.Base.take_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(512,12-512,32); use=FStar.Sequence.Base.fsti(512,12-512,32)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.take_ranks_less_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(513,2-514,50); use=FStar.Sequence.Base.fsti(513,2-514,50)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(514,4-514,16); use=FStar.Sequence.Base.fsti(514,4-514,16)
         (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(514,21-514,50); use=FStar.Sequence.Base.fsti(514,21-514,50)
        (Valid
         ;; def=FStar.Sequence.Base.fsti(514,21-514,50); use=FStar.Sequence.Base.fsti(514,21-514,50)
         (Prims.precedes
          U_zero
          U_zero
          Prims.nat
          Prims.nat
          (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3))
          (FStar.Sequence.Base.length @u0 @x1 @x2))))
       :pattern ((FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3)))
       :qid equation_FStar.Sequence.Base.take_ranks_less_fact.1)))
    :pattern ((FStar.Sequence.Base.take_ranks_less_fact @u0))
    :qid equation_FStar.Sequence.Base.take_ranks_less_fact))
  :named equation_FStar.Sequence.Base.take_ranks_less_fact))
; Equation for FStar.Sequence.Base.take_zero_fact
;;; Fact-ids: Name FStar.Sequence.Base.take_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(545,12-545,26); use=FStar.Sequence.Base.fsti(545,12-545,26)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.take_zero_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(546,2-547,31); use=FStar.Sequence.Base.fsti(546,2-547,31)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(547,4-547,9); use=FStar.Sequence.Base.fsti(547,4-547,9)
         (= @x3 (BoxInt 0)))
        ;; def=FStar.Sequence.Base.fsti(547,14-547,31); use=FStar.Sequence.Base.fsti(547,14-547,31)
        (= (FStar.Sequence.Base.take @u0 @x1 @x2 @x3) (FStar.Sequence.Base.empty @u0 @x1)))
       :pattern ((FStar.Sequence.Base.take @u0 @x1 @x2 @x3))
       :qid equation_FStar.Sequence.Base.take_zero_fact.1)))
    :pattern ((FStar.Sequence.Base.take_zero_fact @u0))
    :qid equation_FStar.Sequence.Base.take_zero_fact))
  :named equation_FStar.Sequence.Base.take_zero_fact))
; Equation for FStar.Sequence.Base.update_maintains_length_fact
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(230,12-230,40); use=FStar.Sequence.Base.fsti(230,12-230,40)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.update_maintains_length_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(231,2-232,36); use=FStar.Sequence.Base.fsti(231,2-232,36)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u0 @x1 @x2))
         (HasType @x4 @x1))
        ;; def=FStar.Sequence.Base.fsti(232,4-232,36); use=FStar.Sequence.Base.fsti(232,4-232,36)
        (=
         (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4))
         (FStar.Sequence.Base.length @u0 @x1 @x2)))
       :pattern
        ((FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4)))
       :qid equation_FStar.Sequence.Base.update_maintains_length_fact.1)))
    :pattern ((FStar.Sequence.Base.update_maintains_length_fact @u0))
    :qid equation_FStar.Sequence.Base.update_maintains_length_fact))
  :named equation_FStar.Sequence.Base.update_maintains_length_fact))
; Equation for FStar.Sequence.Base.update_then_index_fact
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(241,12-241,34); use=FStar.Sequence.Base.fsti(241,12-241,34)
  (forall ((@u0 Universe))
   (! (=
     (Valid (FStar.Sequence.Base.update_then_index_fact @u0))
     ;; def=FStar.Sequence.Base.fsti(242,2-246,59); use=FStar.Sequence.Base.fsti(242,2-246,59)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u0 @x1 @x2))
         (HasType @x4 @x1)
         (HasType @x5 (Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae @u0 @x1 @x2 @x3 @x4))
         ;; def=FStar.Sequence.Base.fsti(244,6-244,18); use=FStar.Sequence.Base.fsti(244,6-244,18)
         (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(245,10-246,59); use=FStar.Sequence.Base.fsti(245,10-246,59)
        (and
         ;; def=FStar.Sequence.Base.fsti(245,10-245,49); use=FStar.Sequence.Base.fsti(245,10-245,49)
         (implies
          ;; def=FStar.Sequence.Base.fsti(245,11-245,16); use=FStar.Sequence.Base.fsti(245,11-245,16)
          (= @x3 @x5)
          ;; def=FStar.Sequence.Base.fsti(245,21-245,48); use=FStar.Sequence.Base.fsti(245,21-245,48)
          (=
           (FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5)
           @x4))
         ;; def=FStar.Sequence.Base.fsti(246,11-246,59); use=FStar.Sequence.Base.fsti(246,11-246,59)
         (implies
          ;; def=FStar.Sequence.Base.fsti(246,12-246,18); use=FStar.Sequence.Base.fsti(246,12-246,18)
          (not (= @x3 @x5))
          ;; def=FStar.Sequence.Base.fsti(246,23-246,58); use=FStar.Sequence.Base.fsti(246,23-246,58)
          (=
           (FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5)
           (FStar.Sequence.Base.index @u0 @x1 @x2 @x5)))))
       :pattern
        ((FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5))
       :qid equation_FStar.Sequence.Base.update_then_index_fact.1)))
    :pattern ((FStar.Sequence.Base.update_then_index_fact @u0))
    :qid equation_FStar.Sequence.Base.update_then_index_fact))
  :named equation_FStar.Sequence.Base.update_then_index_fact))
; Equation for FStar.Sequence.Permutation.index_fun
;;; Fact-ids: Name FStar.Sequence.Permutation.index_fun; Namespace FStar.Sequence.Permutation
(assert
 (! ;; def=FStar.Sequence.Permutation.fsti(40,4-40,13); use=FStar.Sequence.Permutation.fsti(40,4-40,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Sequence.Permutation.index_fun @u0 @x1 @x2)
     (Tm_arrow_debc1828a95e5cf0c41bbd9af33389c1 @u0 @x1 @x2))
    :pattern ((FStar.Sequence.Permutation.index_fun @u0 @x1 @x2))
    :qid equation_FStar.Sequence.Permutation.index_fun))
  :named equation_FStar.Sequence.Permutation.index_fun))
; Equation for FStar.Sequence.Permutation.nat_at_most
;;; Fact-ids: Name FStar.Sequence.Permutation.nat_at_most; Namespace FStar.Sequence.Permutation
(assert
 (! ;; def=FStar.Sequence.Permutation.fsti(37,4-37,15); use=FStar.Sequence.Permutation.fsti(37,4-37,15)
  (forall ((@x0 Term))
   (! (=
     (FStar.Sequence.Permutation.nat_at_most @x0)
     (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))
    :pattern ((FStar.Sequence.Permutation.nat_at_most @x0))
    :qid equation_FStar.Sequence.Permutation.nat_at_most))
  :named equation_FStar.Sequence.Permutation.nat_at_most))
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
; Equation for Prims.l_not
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (= (Prims.l_not @x0) (Prims.l_imp @x0 Prims.l_False))
    :pattern ((Prims.l_not @x0))
    :qid equation_Prims.l_not))
  :named equation_Prims.l_not))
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
; False interpretation
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (iff false (Valid Prims.l_False)) :named false_interp))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.all_seq_facts; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(564,4-564,17); use=FStar.Sequence.Base.fsti(564,4-564,17)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.all_seq_facts @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.all_seq_facts @u0))
    :qid function_token_typing_FStar.Sequence.Base.all_seq_facts))
  :named function_token_typing_FStar.Sequence.Base.all_seq_facts))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.append; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(90,4-90,10); use=FStar.Sequence.Base.fsti(90,4-90,10)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.append@tok @u0) (Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3 @u0))
    :pattern ((FStar.Sequence.Base.append@tok @u0))
    :qid function_token_typing_FStar.Sequence.Base.append))
  :named function_token_typing_FStar.Sequence.Base.append))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.append_sums_lengths_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(201,12-201,36); use=FStar.Sequence.Base.fsti(201,12-201,36)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.append_sums_lengths_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.append_sums_lengths_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.append_sums_lengths_fact))
  :named function_token_typing_FStar.Sequence.Base.append_sums_lengths_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.append_take_drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(527,12-527,44); use=FStar.Sequence.Base.fsti(527,12-527,44)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.append_take_drop_ranks_less_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.append_take_drop_ranks_less_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.append_take_drop_ranks_less_fact))
  :named function_token_typing_FStar.Sequence.Base.append_take_drop_ranks_less_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.build; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(81,4-81,9); use=FStar.Sequence.Base.fsti(81,4-81,9)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.build@tok @u0) (Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3 @u0))
    :pattern ((FStar.Sequence.Base.build@tok @u0))
    :qid function_token_typing_FStar.Sequence.Base.build))
  :named function_token_typing_FStar.Sequence.Base.build))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.build_contains_equiv_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(273,12-273,37); use=FStar.Sequence.Base.fsti(273,12-273,37)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.build_contains_equiv_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.build_contains_equiv_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.build_contains_equiv_fact))
  :named function_token_typing_FStar.Sequence.Base.build_contains_equiv_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.build_increments_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(180,12-180,40); use=FStar.Sequence.Base.fsti(180,12-180,40)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.build_increments_length_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.build_increments_length_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.build_increments_length_fact))
  :named function_token_typing_FStar.Sequence.Base.build_increments_length_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(254,12-254,42); use=FStar.Sequence.Base.fsti(254,12-254,42)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.contains_iff_exists_index_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.contains_iff_exists_index_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.contains_iff_exists_index_fact))
  :named function_token_typing_FStar.Sequence.Base.contains_iff_exists_index_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(298,12-298,43); use=FStar.Sequence.Base.fsti(298,12-298,43)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.drop_contains_equiv_exists_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.drop_contains_equiv_exists_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.drop_contains_equiv_exists_fact))
  :named function_token_typing_FStar.Sequence.Base.drop_contains_equiv_exists_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.drop_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(371,12-371,28); use=FStar.Sequence.Base.fsti(371,12-371,28)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.drop_length_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.drop_length_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.drop_length_fact))
  :named function_token_typing_FStar.Sequence.Base.drop_length_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(499,12-499,32); use=FStar.Sequence.Base.fsti(499,12-499,32)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.drop_ranks_less_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.drop_ranks_less_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.drop_ranks_less_fact))
  :named function_token_typing_FStar.Sequence.Base.drop_ranks_less_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.drop_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(536,12-536,26); use=FStar.Sequence.Base.fsti(536,12-536,26)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.drop_zero_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.drop_zero_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.drop_zero_fact))
  :named function_token_typing_FStar.Sequence.Base.drop_zero_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.element_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(489,12-489,35); use=FStar.Sequence.Base.fsti(489,12-489,35)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.element_ranks_less_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.element_ranks_less_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.element_ranks_less_fact))
  :named function_token_typing_FStar.Sequence.Base.element_ranks_less_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.empty_doesnt_contain_anything_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(264,12-264,46); use=FStar.Sequence.Base.fsti(264,12-264,46)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.empty_doesnt_contain_anything_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.empty_doesnt_contain_anything_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.empty_doesnt_contain_anything_fact))
  :named function_token_typing_FStar.Sequence.Base.empty_doesnt_contain_anything_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.equal; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(123,4-123,9); use=FStar.Sequence.Base.fsti(123,4-123,9)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.equal@tok @u0) (Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2 @u0))
    :pattern ((FStar.Sequence.Base.equal@tok @u0))
    :qid function_token_typing_FStar.Sequence.Base.equal))
  :named function_token_typing_FStar.Sequence.Base.equal))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(311,12-311,26); use=FStar.Sequence.Base.fsti(311,12-311,26)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.equal_def_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.equal_def_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.equal_def_fact))
  :named function_token_typing_FStar.Sequence.Base.equal_def_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.extensionality_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(323,12-323,31); use=FStar.Sequence.Base.fsti(323,12-323,31)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.extensionality_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.extensionality_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.extensionality_fact))
  :named function_token_typing_FStar.Sequence.Base.extensionality_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.index; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,4-72,9); use=FStar.Sequence.Base.fsti(72,4-72,9)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.index@tok @u0) (Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb @u0))
    :pattern ((FStar.Sequence.Base.index@tok @u0))
    :qid function_token_typing_FStar.Sequence.Base.index))
  :named function_token_typing_FStar.Sequence.Base.index))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(134,4-134,13); use=FStar.Sequence.Base.fsti(134,4-134,13)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Sequence.Base.is_prefix@tok @u0)
     (Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2 @u0))
    :pattern ((FStar.Sequence.Base.is_prefix@tok @u0))
    :qid function_token_typing_FStar.Sequence.Base.is_prefix))
  :named function_token_typing_FStar.Sequence.Base.is_prefix))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(336,12-336,30); use=FStar.Sequence.Base.fsti(336,12-336,30)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.is_prefix_def_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.is_prefix_def_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.is_prefix_def_fact))
  :named function_token_typing_FStar.Sequence.Base.is_prefix_def_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.length_of_empty_is_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(156,12-156,40); use=FStar.Sequence.Base.fsti(156,12-156,40)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.length_of_empty_is_zero_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.length_of_empty_is_zero_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.length_of_empty_is_zero_fact))
  :named function_token_typing_FStar.Sequence.Base.length_of_empty_is_zero_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.length_zero_implies_empty_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(164,12-164,42); use=FStar.Sequence.Base.fsti(164,12-164,42)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.length_zero_implies_empty_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.length_zero_implies_empty_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.length_zero_implies_empty_fact))
  :named function_token_typing_FStar.Sequence.Base.length_zero_implies_empty_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.rank_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(480,12-480,25); use=FStar.Sequence.Base.fsti(480,12-480,25)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.rank_def_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.rank_def_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.rank_def_fact))
  :named function_token_typing_FStar.Sequence.Base.rank_def_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.singleton_length_one_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(171,12-171,37); use=FStar.Sequence.Base.fsti(171,12-171,37)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.singleton_length_one_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.singleton_length_one_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.singleton_length_one_fact))
  :named function_token_typing_FStar.Sequence.Base.singleton_length_one_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(285,12-285,43); use=FStar.Sequence.Base.fsti(285,12-285,43)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.take_contains_equiv_exists_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.take_contains_equiv_exists_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.take_contains_equiv_exists_fact))
  :named function_token_typing_FStar.Sequence.Base.take_contains_equiv_exists_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.take_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(348,12-348,28); use=FStar.Sequence.Base.fsti(348,12-348,28)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.take_length_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.take_length_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.take_length_fact))
  :named function_token_typing_FStar.Sequence.Base.take_length_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.take_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(512,12-512,32); use=FStar.Sequence.Base.fsti(512,12-512,32)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.take_ranks_less_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.take_ranks_less_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.take_ranks_less_fact))
  :named function_token_typing_FStar.Sequence.Base.take_ranks_less_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.take_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(545,12-545,26); use=FStar.Sequence.Base.fsti(545,12-545,26)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.take_zero_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.take_zero_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.take_zero_fact))
  :named function_token_typing_FStar.Sequence.Base.take_zero_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(230,12-230,40); use=FStar.Sequence.Base.fsti(230,12-230,40)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.update_maintains_length_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.update_maintains_length_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.update_maintains_length_fact))
  :named function_token_typing_FStar.Sequence.Base.update_maintains_length_fact))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(241,12-241,34); use=FStar.Sequence.Base.fsti(241,12-241,34)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.update_then_index_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.update_then_index_fact @u0))
    :qid function_token_typing_FStar.Sequence.Base.update_then_index_fact))
  :named function_token_typing_FStar.Sequence.Base.update_then_index_fact))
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
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named function_token_typing_Prims.l_False))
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
; haseq for Tm_refine_05f23a34de0c19792bb8d663201af6cc
;;; Fact-ids: Name FStar.Sequence.Base.take; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(109,36-109,69); use=FStar.Sequence.Base.fsti(109,36-109,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u0 @x1 @x2))))
    :qid haseqTm_refine_05f23a34de0c19792bb8d663201af6cc))
  :named haseqTm_refine_05f23a34de0c19792bb8d663201af6cc))
; haseq for Tm_refine_221b0a3a230a2592e694ffc5985b3be4
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Base.fsti(316,35-316,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_221b0a3a230a2592e694ffc5985b3be4 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_221b0a3a230a2592e694ffc5985b3be4 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_221b0a3a230a2592e694ffc5985b3be4))
  :named haseqTm_refine_221b0a3a230a2592e694ffc5985b3be4))
; haseq for Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,67-242,102); use=FStar.Sequence.Base.fsti(242,67-242,102)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae))
  :named haseqTm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae))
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
; haseq for Tm_refine_338a0a8d84a4ff0eaabaf3609619fd6a
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,37-242,100); use=FStar.Sequence.Base.fsti(242,37-242,100)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_338a0a8d84a4ff0eaabaf3609619fd6a @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_338a0a8d84a4ff0eaabaf3609619fd6a @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_338a0a8d84a4ff0eaabaf3609619fd6a))
  :named haseqTm_refine_338a0a8d84a4ff0eaabaf3609619fd6a))
; haseq for Tm_refine_44803f3b37dc634b6eec2723c239d737
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(425,14-425,72); use=FStar.Sequence.Base.fsti(425,14-425,72)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_44803f3b37dc634b6eec2723c239d737 @u0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_44803f3b37dc634b6eec2723c239d737 @u0))))
    :qid haseqTm_refine_44803f3b37dc634b6eec2723c239d737))
  :named haseqTm_refine_44803f3b37dc634b6eec2723c239d737))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_7ff6b523b1cbb229223bd81cf1303a87
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,44-242,100); use=FStar.Sequence.Base.fsti(242,44-242,100)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7ff6b523b1cbb229223bd81cf1303a87 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_7ff6b523b1cbb229223bd81cf1303a87 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_7ff6b523b1cbb229223bd81cf1303a87))
  :named haseqTm_refine_7ff6b523b1cbb229223bd81cf1303a87))
; haseq for Tm_refine_98660dd1aa886eb2cb14918c16c48dc7
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(449,14-449,72); use=FStar.Sequence.Base.fsti(449,14-449,72)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_98660dd1aa886eb2cb14918c16c48dc7 @u0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_98660dd1aa886eb2cb14918c16c48dc7 @u0))))
    :qid haseqTm_refine_98660dd1aa886eb2cb14918c16c48dc7))
  :named haseqTm_refine_98660dd1aa886eb2cb14918c16c48dc7))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_a469932a9415ae1262add82d475afe2e
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,44-191,76); use=FStar.Sequence.Base.fsti(191,44-191,76)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a469932a9415ae1262add82d475afe2e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_a469932a9415ae1262add82d475afe2e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_a469932a9415ae1262add82d475afe2e))
  :named haseqTm_refine_a469932a9415ae1262add82d475afe2e))
; haseq for Tm_refine_ab942e165deda51058c658372e5bc9fd
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,50-220,85); use=FStar.Sequence.Base.fsti(220,50-220,85)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_ab942e165deda51058c658372e5bc9fd @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_ab942e165deda51058c658372e5bc9fd @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_ab942e165deda51058c658372e5bc9fd))
  :named haseqTm_refine_ab942e165deda51058c658372e5bc9fd))
; haseq for Tm_refine_c1424615841f28cac7fc34e92b7ff33c
;;; Fact-ids: Name FStar.Sequence.Permutation.nat_at_most; Namespace FStar.Sequence.Permutation
(assert
 (! ;; def=FStar.Sequence.Permutation.fsti(37,26-37,41); use=FStar.Sequence.Permutation.fsti(37,26-37,41)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0))))
    :qid haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named haseqTm_refine_c1424615841f28cac7fc34e92b7ff33c))
; haseq for Tm_refine_cbf770e524ca53b6017e68641a1ba216
;;; Fact-ids: Name FStar.Sequence.Base.index; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,37-72,57); use=FStar.Sequence.Base.fsti(72,37-72,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.nat)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u0 @x1 @x2))))
    :qid haseqTm_refine_cbf770e524ca53b6017e68641a1ba216))
  :named haseqTm_refine_cbf770e524ca53b6017e68641a1ba216))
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
; interpretation_Tm_abs_0547a0b7a41ddd08a4dee7e0e4528800
;;; Fact-ids: Name FStar.Sequence.Base.index_into_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(385,45-387,62); use=FStar.Sequence.Base.fsti(385,45-387,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_0547a0b7a41ddd08a4dee7e0e4528800 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_LessThan @x0 (Prims.op_Subtraction (FStar.Sequence.Base.length @u1 @x2 @x3) @x4)))
      (Prims.eq2
       @u1
       @x2
       (FStar.Sequence.Base.index @u1 @x2 (FStar.Sequence.Base.drop @u1 @x2 @x3 @x4) @x0)
       (FStar.Sequence.Base.index @u1 @x2 @x3 (Prims.op_Addition @x0 @x4)))))
    :pattern ((ApplyTT (Tm_abs_0547a0b7a41ddd08a4dee7e0e4528800 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_0547a0b7a41ddd08a4dee7e0e4528800))
  :named interpretation_Tm_abs_0547a0b7a41ddd08a4dee7e0e4528800))
; interpretation_Tm_abs_0567540a498d367dd4c82d903ec71019
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(450,36-452,56); use=FStar.Sequence.Base.fsti(450,36-452,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0567540a498d367dd4c82d903ec71019 @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_cd0a6c034c477e0204c9914ff3e2142e @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_0567540a498d367dd4c82d903ec71019 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_0567540a498d367dd4c82d903ec71019))
  :named interpretation_Tm_abs_0567540a498d367dd4c82d903ec71019))
; interpretation_Tm_abs_05b275bd502bbe5a76125f9dc399ddf3
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(299,36-301,83); use=FStar.Sequence.Base.fsti(299,36-301,83)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_05b275bd502bbe5a76125f9dc399ddf3 @u1 @x2) @x0)
     (Prims.l_Forall
      U_zero
      (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u1 @x2 @x0)
      (Tm_abs_fe6e2d90dbe9654ec9c9320dcd50c702 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_05b275bd502bbe5a76125f9dc399ddf3 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_05b275bd502bbe5a76125f9dc399ddf3))
  :named interpretation_Tm_abs_05b275bd502bbe5a76125f9dc399ddf3))
; interpretation_Tm_abs_0f68edc689110ec65757bb37ca205f73
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(337,37-341,52); use=FStar.Sequence.Base.fsti(337,37-341,52)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_0f68edc689110ec65757bb37ca205f73 @u1 @x2) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x2)
      (Tm_abs_b98ffc521d5e3891c5620ece7724af20 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_0f68edc689110ec65757bb37ca205f73 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_0f68edc689110ec65757bb37ca205f73))
  :named interpretation_Tm_abs_0f68edc689110ec65757bb37ca205f73))
; interpretation_Tm_abs_1151c47a1d95c0c6ca34be1d50a8d6e0
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(475,36-476,62); use=FStar.Sequence.Base.fsti(475,36-476,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_1151c47a1d95c0c6ca34be1d50a8d6e0 @u1 @x2) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_45500d2682a3310c264f56d5dacb9b43 @x2 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_1151c47a1d95c0c6ca34be1d50a8d6e0 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_1151c47a1d95c0c6ca34be1d50a8d6e0))
  :named interpretation_Tm_abs_1151c47a1d95c0c6ca34be1d50a8d6e0))
; interpretation_Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8
;;; Fact-ids: Name FStar.Sequence.Base.rank_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(481,24-481,61); use=FStar.Sequence.Base.fsti(481,24-481,61)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8 @u1) @x0)
     (Prims.l_Forall @u1 @x0 (Tm_abs_fdfdaa4d1129c117bdc941c29a8ffcf1 @x0 @u1)))
    :pattern ((ApplyTT (Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8 @u1) @x0))
    :qid interpretation_Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8))
  :named interpretation_Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8))
; interpretation_Tm_abs_128e49cd4bfc24f44b1663478d182ce6
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(437,53-439,37); use=FStar.Sequence.Base.fsti(437,53-439,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_128e49cd4bfc24f44b1663478d182ce6 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_32fd72341335f10c0ef8c0af529a105b @x3 @u2 @x1 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_128e49cd4bfc24f44b1663478d182ce6 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_128e49cd4bfc24f44b1663478d182ce6))
  :named interpretation_Tm_abs_128e49cd4bfc24f44b1663478d182ce6))
; interpretation_Tm_abs_163806e326ca2b51f157df11d49a36da
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(463,45-465,37); use=FStar.Sequence.Base.fsti(463,45-465,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_163806e326ca2b51f157df11d49a36da @u1 @x2 @x3) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_a33febf114cfaf3ad847528c12555a33 @x2 @u1 @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_163806e326ca2b51f157df11d49a36da @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_163806e326ca2b51f157df11d49a36da))
  :named interpretation_Tm_abs_163806e326ca2b51f157df11d49a36da))
; interpretation_Tm_abs_19ec8aaff27090d9e0464fd74e6464d0
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(231,24-232,36); use=FStar.Sequence.Base.fsti(231,24-232,36)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_19ec8aaff27090d9e0464fd74e6464d0 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_e396a48c039bce289ea22703129920ea @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_19ec8aaff27090d9e0464fd74e6464d0 @u1) @x0))
    :qid interpretation_Tm_abs_19ec8aaff27090d9e0464fd74e6464d0))
  :named interpretation_Tm_abs_19ec8aaff27090d9e0464fd74e6464d0))
; interpretation_Tm_abs_1ada9c02d256ad954b52b91efd105150
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(337,24-341,52); use=FStar.Sequence.Base.fsti(337,24-341,52)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_1ada9c02d256ad954b52b91efd105150 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_0f68edc689110ec65757bb37ca205f73 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_1ada9c02d256ad954b52b91efd105150 @u1) @x0))
    :qid interpretation_Tm_abs_1ada9c02d256ad954b52b91efd105150))
  :named interpretation_Tm_abs_1ada9c02d256ad954b52b91efd105150))
; interpretation_Tm_abs_1bf2820421acd7ed210c109892ba34d9
;;; Fact-ids: Name FStar.Sequence.Base.append_then_take_or_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(413,48-415,73); use=FStar.Sequence.Base.fsti(413,48-415,73)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_1bf2820421acd7ed210c109892ba34d9 @u1 @x2 @x3) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_d498c597f803acdee7a21fc346f300cf @u1 @x2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_1bf2820421acd7ed210c109892ba34d9 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_1bf2820421acd7ed210c109892ba34d9))
  :named interpretation_Tm_abs_1bf2820421acd7ed210c109892ba34d9))
; interpretation_Tm_abs_1c5479f9bcf19a8dcfe9bee1b9ee17fb
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(255,36-256,91); use=FStar.Sequence.Base.fsti(255,36-256,91)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_1c5479f9bcf19a8dcfe9bee1b9ee17fb @u1 @x2) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_ec0a291bfe14c019921de1fd4fe0cb8d @x2 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_1c5479f9bcf19a8dcfe9bee1b9ee17fb @u1 @x2) @x0))
    :qid interpretation_Tm_abs_1c5479f9bcf19a8dcfe9bee1b9ee17fb))
  :named interpretation_Tm_abs_1c5479f9bcf19a8dcfe9bee1b9ee17fb))
; interpretation_Tm_abs_1f2dda945a978075dcf33fe073bd9975
;;; Fact-ids: Name FStar.Sequence.Base.append_sums_lengths_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(202,37-203,49); use=FStar.Sequence.Base.fsti(202,37-203,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_1f2dda945a978075dcf33fe073bd9975 @u1 @x2) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x2)
      (Tm_abs_a2956f6222d1cd552e85c7df67ba2e4b @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_1f2dda945a978075dcf33fe073bd9975 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_1f2dda945a978075dcf33fe073bd9975))
  :named interpretation_Tm_abs_1f2dda945a978075dcf33fe073bd9975))
; interpretation_Tm_abs_22069a172c56fc0ceb788d820e7b177e
;;; Fact-ids: Name FStar.Sequence.Base.drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(500,24-501,56); use=FStar.Sequence.Base.fsti(500,24-501,56)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_22069a172c56fc0ceb788d820e7b177e @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_a5e642002be72df1dc34d516e38cf44c @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_22069a172c56fc0ceb788d820e7b177e @u1) @x0))
    :qid interpretation_Tm_abs_22069a172c56fc0ceb788d820e7b177e))
  :named interpretation_Tm_abs_22069a172c56fc0ceb788d820e7b177e))
; interpretation_Tm_abs_226980d47f02bb277fa3a3454c1e0d86
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,24-246,59); use=FStar.Sequence.Base.fsti(242,24-246,59)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_226980d47f02bb277fa3a3454c1e0d86 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_50fe357bd8893ddee0c8a682b5d7d3b6 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_226980d47f02bb277fa3a3454c1e0d86 @u1) @x0))
    :qid interpretation_Tm_abs_226980d47f02bb277fa3a3454c1e0d86))
  :named interpretation_Tm_abs_226980d47f02bb277fa3a3454c1e0d86))
; interpretation_Tm_abs_23022bb4b3afe68f0d0ef55ef7d16e5c
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,50-223,78); use=FStar.Sequence.Base.fsti(220,50-223,78)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_23022bb4b3afe68f0d0ef55ef7d16e5c @u1 @x2 @x3 @x4) @x0)
     (Prims.l_and
      (Prims.l_imp
       (Prims.b2t (Prims.op_LessThan @x0 (FStar.Sequence.Base.length @u1 @x2 @x3)))
       (Prims.eq2
        @u1
        @x2
        (FStar.Sequence.Base.index @u1 @x2 (FStar.Sequence.Base.append @u1 @x2 @x3 @x4) @x0)
        (FStar.Sequence.Base.index @u1 @x2 @x3 @x0)))
      (Prims.l_imp
       (Prims.b2t (Prims.op_LessThanOrEqual (FStar.Sequence.Base.length @u1 @x2 @x3) @x0))
       (Prims.eq2
        @u1
        @x2
        (FStar.Sequence.Base.index @u1 @x2 (FStar.Sequence.Base.append @u1 @x2 @x3 @x4) @x0)
        (FStar.Sequence.Base.index
         @u1
         @x2
         @x4
         (Prims.op_Subtraction @x0 (FStar.Sequence.Base.length @u1 @x2 @x3)))))))
    :pattern ((ApplyTT (Tm_abs_23022bb4b3afe68f0d0ef55ef7d16e5c @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_23022bb4b3afe68f0d0ef55ef7d16e5c))
  :named interpretation_Tm_abs_23022bb4b3afe68f0d0ef55ef7d16e5c))
; interpretation_Tm_abs_25eae9a1fe222cc6d05eb9258c224c9a
;;; Fact-ids: Name FStar.Sequence.Base.drop_then_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(556,45-557,61); use=FStar.Sequence.Base.fsti(556,45-557,61)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_25eae9a1fe222cc6d05eb9258c224c9a @x1 @u2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_LessThanOrEqual
        (Prims.op_Addition @x1 @x0)
        (FStar.Sequence.Base.length @u2 @x3 @x4)))
      (Prims.eq2
       @u2
       (FStar.Sequence.Base.seq @u2 @x3)
       (FStar.Sequence.Base.drop @u2 @x3 (FStar.Sequence.Base.drop @u2 @x3 @x4 @x1) @x0)
       (FStar.Sequence.Base.drop @u2 @x3 @x4 (Prims.op_Addition @x1 @x0)))))
    :pattern ((ApplyTT (Tm_abs_25eae9a1fe222cc6d05eb9258c224c9a @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_25eae9a1fe222cc6d05eb9258c224c9a))
  :named interpretation_Tm_abs_25eae9a1fe222cc6d05eb9258c224c9a))
; interpretation_Tm_abs_2ef6e4784b6dcb645a47e378db89730c
;;; Fact-ids: Name FStar.Sequence.Base.build_contains_equiv_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(274,44-275,56); use=FStar.Sequence.Base.fsti(274,44-275,56)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_2ef6e4784b6dcb645a47e378db89730c @x1 @u2 @x3 @x4) @x0)
     (Prims.l_iff
      (FStar.Sequence.Base.contains @u2 @x1 (FStar.Sequence.Base.build @u2 @x1 @x3 @x4) @x0)
      (Prims.l_or (Prims.eq2 @u2 @x1 @x4 @x0) (FStar.Sequence.Base.contains @u2 @x1 @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_2ef6e4784b6dcb645a47e378db89730c @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_2ef6e4784b6dcb645a47e378db89730c))
  :named interpretation_Tm_abs_2ef6e4784b6dcb645a47e378db89730c))
; interpretation_Tm_abs_302d626478169f0b02fc58261f2406b3
;;; Fact-ids: Name FStar.Sequence.Base.index_into_take_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(362,24-364,62); use=FStar.Sequence.Base.fsti(362,24-364,62)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_302d626478169f0b02fc58261f2406b3 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_dafdd1e772dbd3045ee9b2be1b5978d1 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_302d626478169f0b02fc58261f2406b3 @u1) @x0))
    :qid interpretation_Tm_abs_302d626478169f0b02fc58261f2406b3))
  :named interpretation_Tm_abs_302d626478169f0b02fc58261f2406b3))
; interpretation_Tm_abs_32496a3b09f953599fe1c9eea11881e1
;;; Fact-ids: Name FStar.Sequence.Base.drop_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(537,36-538,27); use=FStar.Sequence.Base.fsti(537,36-538,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_32496a3b09f953599fe1c9eea11881e1 @u1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_Equality Prims.int @x0 (BoxInt 0)))
      (Prims.eq2
       @u1
       (FStar.Sequence.Base.seq @u1 @x2)
       (FStar.Sequence.Base.drop @u1 @x2 @x3 @x0)
       @x3)))
    :pattern ((ApplyTT (Tm_abs_32496a3b09f953599fe1c9eea11881e1 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_32496a3b09f953599fe1c9eea11881e1))
  :named interpretation_Tm_abs_32496a3b09f953599fe1c9eea11881e1))
; interpretation_Tm_abs_32fd72341335f10c0ef8c0af529a105b
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(437,53-439,37); use=FStar.Sequence.Base.fsti(437,53-439,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_32fd72341335f10c0ef8c0af529a105b @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_AmpAmp
        (Prims.op_LessThanOrEqual @x0 @x1)
        (Prims.op_LessThan @x1 (FStar.Sequence.Base.length @u2 @x3 @x4))))
      (Prims.eq2
       @u2
       (FStar.Sequence.Base.seq @u2 @x3)
       (FStar.Sequence.Base.take @u2 @x3 (FStar.Sequence.Base.update @u2 @x3 @x4 @x1 @x5) @x0)
       (FStar.Sequence.Base.take @u2 @x3 @x4 @x0))))
    :pattern ((ApplyTT (Tm_abs_32fd72341335f10c0ef8c0af529a105b @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_32fd72341335f10c0ef8c0af529a105b))
  :named interpretation_Tm_abs_32fd72341335f10c0ef8c0af529a105b))
; interpretation_Tm_abs_35539c5642d9f42cc134fab540dd470b
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(450,53-452,56); use=FStar.Sequence.Base.fsti(450,53-452,56)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_35539c5642d9f42cc134fab540dd470b @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_44b226c12a2b48ec18f1faf0c8b4ab99 @x3 @u2 @x1 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_35539c5642d9f42cc134fab540dd470b @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_35539c5642d9f42cc134fab540dd470b))
  :named interpretation_Tm_abs_35539c5642d9f42cc134fab540dd470b))
; interpretation_Tm_abs_35b18bb466d94cee8611661b19248d4a
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(340,7-341,52); use=FStar.Sequence.Base.fsti(340,7-341,52)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_35b18bb466d94cee8611661b19248d4a @u1 @x2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThan @x0 (FStar.Sequence.Base.length @u1 @x2 @x3)))
      (Prims.eq2
       @u1
       @x2
       (FStar.Sequence.Base.index @u1 @x2 @x3 @x0)
       (FStar.Sequence.Base.index @u1 @x2 @x4 @x0))))
    :pattern ((ApplyTT (Tm_abs_35b18bb466d94cee8611661b19248d4a @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_35b18bb466d94cee8611661b19248d4a))
  :named interpretation_Tm_abs_35b18bb466d94cee8611661b19248d4a))
; interpretation_Tm_abs_37206327e5cf6912d430e1af86a052b1
;;; Fact-ids: Name FStar.Sequence.Base.build_contains_equiv_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(274,44-275,56); use=FStar.Sequence.Base.fsti(274,44-275,56)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_37206327e5cf6912d430e1af86a052b1 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_2ef6e4784b6dcb645a47e378db89730c @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_37206327e5cf6912d430e1af86a052b1 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_37206327e5cf6912d430e1af86a052b1))
  :named interpretation_Tm_abs_37206327e5cf6912d430e1af86a052b1))
; interpretation_Tm_abs_3742d8b903757a0a84a57d79ddbd78fe
;;; Fact-ids: Name FStar.Sequence.Base.drop_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(372,36-374,54); use=FStar.Sequence.Base.fsti(372,36-374,54)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_3742d8b903757a0a84a57d79ddbd78fe @u1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThanOrEqual @x0 (FStar.Sequence.Base.length @u1 @x2 @x3)))
      (Prims.b2t
       (Prims.op_Equality
        Prims.int
        (FStar.Sequence.Base.length @u1 @x2 (FStar.Sequence.Base.drop @u1 @x2 @x3 @x0))
        (Prims.op_Subtraction (FStar.Sequence.Base.length @u1 @x2 @x3) @x0)))))
    :pattern ((ApplyTT (Tm_abs_3742d8b903757a0a84a57d79ddbd78fe @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_3742d8b903757a0a84a57d79ddbd78fe))
  :named interpretation_Tm_abs_3742d8b903757a0a84a57d79ddbd78fe))
; interpretation_Tm_abs_38047181deb5d94353d248ded165b7c7
;;; Fact-ids: Name FStar.Sequence.Base.index_into_take_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(362,45-364,62); use=FStar.Sequence.Base.fsti(362,45-364,62)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_38047181deb5d94353d248ded165b7c7 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_AmpAmp
        (Prims.op_LessThan @x0 @x1)
        (Prims.op_LessThanOrEqual @x1 (FStar.Sequence.Base.length @u2 @x3 @x4))))
      (Prims.eq2
       @u2
       @x3
       (FStar.Sequence.Base.index @u2 @x3 (FStar.Sequence.Base.take @u2 @x3 @x4 @x1) @x0)
       (FStar.Sequence.Base.index @u2 @x3 @x4 @x0))))
    :pattern ((ApplyTT (Tm_abs_38047181deb5d94353d248ded165b7c7 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_38047181deb5d94353d248ded165b7c7))
  :named interpretation_Tm_abs_38047181deb5d94353d248ded165b7c7))
; interpretation_Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(450,24-452,56); use=FStar.Sequence.Base.fsti(450,24-452,56)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_0567540a498d367dd4c82d903ec71019 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a @u1) @x0))
    :qid interpretation_Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a))
  :named interpretation_Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a))
; interpretation_Tm_abs_3d6c4ade4f10fee97b2484384d37b647
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(286,36-288,82); use=FStar.Sequence.Base.fsti(286,36-288,82)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_3d6c4ade4f10fee97b2484384d37b647 @u1 @x2) @x0)
     (Prims.l_Forall
      U_zero
      (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u1 @x2 @x0)
      (Tm_abs_a5a5595c8a20ba0bc0036f82e0d5ba1b @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_3d6c4ade4f10fee97b2484384d37b647 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_3d6c4ade4f10fee97b2484384d37b647))
  :named interpretation_Tm_abs_3d6c4ade4f10fee97b2484384d37b647))
; interpretation_Tm_abs_3f61847578758d35759ddb879673a3ba
;;; Fact-ids: Name FStar.Sequence.Base.length_of_empty_is_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(157,2-157,67); use=FStar.Sequence.Base.fsti(157,2-157,67)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_3f61847578758d35759ddb879673a3ba @u1) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.int
       (FStar.Sequence.Base.length @u1 @x0 (FStar.Sequence.Base.empty @u1 @x0))
       (BoxInt 0))))
    :pattern ((ApplyTT (Tm_abs_3f61847578758d35759ddb879673a3ba @u1) @x0))
    :qid interpretation_Tm_abs_3f61847578758d35759ddb879673a3ba))
  :named interpretation_Tm_abs_3f61847578758d35759ddb879673a3ba))
; interpretation_Tm_abs_3fa0ad8b26c83a3c13c48a1994dd3194
;;; Fact-ids: Name FStar.Sequence.Base.append_take_drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(528,36-529,80); use=FStar.Sequence.Base.fsti(528,36-529,80)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_3fa0ad8b26c83a3c13c48a1994dd3194 @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_a710644814e219739b2e48a7dc52af1c @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_3fa0ad8b26c83a3c13c48a1994dd3194 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_3fa0ad8b26c83a3c13c48a1994dd3194))
  :named interpretation_Tm_abs_3fa0ad8b26c83a3c13c48a1994dd3194))
; interpretation_Tm_abs_431f1bb3b516852ea68e0e6ab7eee31e
;;; Fact-ids: Name FStar.Sequence.Base.element_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(490,36-491,47); use=FStar.Sequence.Base.fsti(490,36-491,47)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_431f1bb3b516852ea68e0e6ab7eee31e @u1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThan @x0 (FStar.Sequence.Base.length @u1 @x2 @x3)))
      (Prims.precedes
       @u1
       @u1
       @x2
       (FStar.Sequence.Base.seq @u1 @x2)
       (FStar.Sequence.Base.rank @u1 @x2 (FStar.Sequence.Base.index @u1 @x2 @x3 @x0))
       (FStar.Sequence.Base.rank @u1 (FStar.Sequence.Base.seq @u1 @x2) @x3))))
    :pattern ((ApplyTT (Tm_abs_431f1bb3b516852ea68e0e6ab7eee31e @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_431f1bb3b516852ea68e0e6ab7eee31e))
  :named interpretation_Tm_abs_431f1bb3b516852ea68e0e6ab7eee31e))
; interpretation_Tm_abs_43f22e9132fb58a8711b38c8198c2c68
;;; Fact-ids: Name FStar.Sequence.Base.empty_doesnt_contain_anything_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(265,24-265,79); use=FStar.Sequence.Base.fsti(265,24-265,79)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (=
     (ApplyTT (Tm_abs_43f22e9132fb58a8711b38c8198c2c68 @x1 @u2) @x0)
     (Prims.l_not (FStar.Sequence.Base.contains @u2 @x1 (FStar.Sequence.Base.empty @u2 @x1) @x0)))
    :pattern ((ApplyTT (Tm_abs_43f22e9132fb58a8711b38c8198c2c68 @x1 @u2) @x0))
    :qid interpretation_Tm_abs_43f22e9132fb58a8711b38c8198c2c68))
  :named interpretation_Tm_abs_43f22e9132fb58a8711b38c8198c2c68))
; interpretation_Tm_abs_44b226c12a2b48ec18f1faf0c8b4ab99
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(450,53-452,56); use=FStar.Sequence.Base.fsti(450,53-452,56)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_44b226c12a2b48ec18f1faf0c8b4ab99 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_AmpAmp
        (Prims.op_LessThanOrEqual @x0 @x1)
        (Prims.op_LessThan @x1 (FStar.Sequence.Base.length @u2 @x3 @x4))))
      (Prims.eq2
       @u2
       (FStar.Sequence.Base.seq @u2 @x3)
       (FStar.Sequence.Base.drop @u2 @x3 (FStar.Sequence.Base.update @u2 @x3 @x4 @x1 @x5) @x0)
       (FStar.Sequence.Base.update
        @u2
        @x3
        (FStar.Sequence.Base.drop @u2 @x3 @x4 @x0)
        (Prims.op_Subtraction @x1 @x0)
        @x5))))
    :pattern ((ApplyTT (Tm_abs_44b226c12a2b48ec18f1faf0c8b4ab99 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_44b226c12a2b48ec18f1faf0c8b4ab99))
  :named interpretation_Tm_abs_44b226c12a2b48ec18f1faf0c8b4ab99))
; interpretation_Tm_abs_45500d2682a3310c264f56d5dacb9b43
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(475,44-476,62); use=FStar.Sequence.Base.fsti(475,44-476,62)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_45500d2682a3310c264f56d5dacb9b43 @x1 @u2 @x3) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_c84e5cc8abb5d1d4e77c86591dfe8a4c @u2 @x1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_45500d2682a3310c264f56d5dacb9b43 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_45500d2682a3310c264f56d5dacb9b43))
  :named interpretation_Tm_abs_45500d2682a3310c264f56d5dacb9b43))
; interpretation_Tm_abs_46c2f10008cabfdc19a17a45d77ae776
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(437,36-439,37); use=FStar.Sequence.Base.fsti(437,36-439,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_46c2f10008cabfdc19a17a45d77ae776 @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_48397b3a28299541507a2be40c84d3d1 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_46c2f10008cabfdc19a17a45d77ae776 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_46c2f10008cabfdc19a17a45d77ae776))
  :named interpretation_Tm_abs_46c2f10008cabfdc19a17a45d77ae776))
; interpretation_Tm_abs_48397b3a28299541507a2be40c84d3d1
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(437,45-439,37); use=FStar.Sequence.Base.fsti(437,45-439,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_48397b3a28299541507a2be40c84d3d1 @u1 @x2 @x3) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_128e49cd4bfc24f44b1663478d182ce6 @x2 @u1 @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_48397b3a28299541507a2be40c84d3d1 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_48397b3a28299541507a2be40c84d3d1))
  :named interpretation_Tm_abs_48397b3a28299541507a2be40c84d3d1))
; interpretation_Tm_abs_4868be7d593c50694a0c86cba212f1e0
;;; Fact-ids: Name FStar.Sequence.Base.build_increments_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(181,24-182,37); use=FStar.Sequence.Base.fsti(181,24-182,37)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_4868be7d593c50694a0c86cba212f1e0 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_7d7c2308853335e5f6a27bb57b44091c @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_4868be7d593c50694a0c86cba212f1e0 @u1) @x0))
    :qid interpretation_Tm_abs_4868be7d593c50694a0c86cba212f1e0))
  :named interpretation_Tm_abs_4868be7d593c50694a0c86cba212f1e0))
; interpretation_Tm_abs_4b38e8771f80643b2dc6e12f74a1057c
;;; Fact-ids: Name FStar.Sequence.Base.extensionality_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(324,36-325,24); use=FStar.Sequence.Base.fsti(324,36-325,24)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_4b38e8771f80643b2dc6e12f74a1057c @u1 @x2) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x2)
      (Tm_abs_de8bc80a281335391bd3fab6d1ea8fa2 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_4b38e8771f80643b2dc6e12f74a1057c @u1 @x2) @x0))
    :qid interpretation_Tm_abs_4b38e8771f80643b2dc6e12f74a1057c))
  :named interpretation_Tm_abs_4b38e8771f80643b2dc6e12f74a1057c))
; interpretation_Tm_abs_4e1d22fbb8c9897184de820b62c02550
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(426,53-428,50); use=FStar.Sequence.Base.fsti(426,53-428,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_4e1d22fbb8c9897184de820b62c02550 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_60a5e4ff4d5b4a5d7fe79d2e2974c1f0 @x3 @u2 @x1 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_4e1d22fbb8c9897184de820b62c02550 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_4e1d22fbb8c9897184de820b62c02550))
  :named interpretation_Tm_abs_4e1d22fbb8c9897184de820b62c02550))
; interpretation_Tm_abs_4e7dedf32184306271715862156c3c04
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(426,24-428,50); use=FStar.Sequence.Base.fsti(426,24-428,50)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_4e7dedf32184306271715862156c3c04 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_5ab85dc9a0f1d91e16b4edecb270a19e @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_4e7dedf32184306271715862156c3c04 @u1) @x0))
    :qid interpretation_Tm_abs_4e7dedf32184306271715862156c3c04))
  :named interpretation_Tm_abs_4e7dedf32184306271715862156c3c04))
; interpretation_Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,24-194,59); use=FStar.Sequence.Base.fsti(191,24-194,59)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_6da5fcb3535a6ceba4e0a7f3074522bb @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58 @u1) @x0))
    :qid interpretation_Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58))
  :named interpretation_Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58))
; interpretation_Tm_abs_50fe357bd8893ddee0c8a682b5d7d3b6
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,36-246,59); use=FStar.Sequence.Base.fsti(242,36-246,59)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_50fe357bd8893ddee0c8a682b5d7d3b6 @u1 @x2) @x0)
     (Prims.l_Forall
      U_zero
      (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u1 @x2 @x0)
      (Tm_abs_e67749f29f6687f5dd07bc5e74b5fffe @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_50fe357bd8893ddee0c8a682b5d7d3b6 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_50fe357bd8893ddee0c8a682b5d7d3b6))
  :named interpretation_Tm_abs_50fe357bd8893ddee0c8a682b5d7d3b6))
; interpretation_Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd
;;; Fact-ids: Name FStar.Sequence.Base.drop_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(372,24-374,54); use=FStar.Sequence.Base.fsti(372,24-374,54)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_9d94edcb77915b61ad1f5d7b495a65d3 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd @u1) @x0))
    :qid interpretation_Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd))
  :named interpretation_Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd))
; interpretation_Tm_abs_529cc047b7fe0d013db7fc528d950c3a
;;; Fact-ids: Name FStar.Sequence.Base.append_take_drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(528,45-529,80); use=FStar.Sequence.Base.fsti(528,45-529,80)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_529cc047b7fe0d013db7fc528d950c3a @x1 @u2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_AmpAmp
        (Prims.op_LessThan @x1 @x0)
        (Prims.op_LessThanOrEqual @x0 (FStar.Sequence.Base.length @u2 @x3 @x4))))
      (Prims.precedes
       U_zero
       U_zero
       Prims.nat
       Prims.nat
       (FStar.Sequence.Base.length
        @u2
        @x3
        (FStar.Sequence.Base.append
         @u2
         @x3
         (FStar.Sequence.Base.take @u2 @x3 @x4 @x1)
         (FStar.Sequence.Base.drop @u2 @x3 @x4 @x0)))
       (FStar.Sequence.Base.length @u2 @x3 @x4))))
    :pattern ((ApplyTT (Tm_abs_529cc047b7fe0d013db7fc528d950c3a @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_529cc047b7fe0d013db7fc528d950c3a))
  :named interpretation_Tm_abs_529cc047b7fe0d013db7fc528d950c3a))
; interpretation_Tm_abs_530758dbb0ba1d484373525421a7f98a
;;; Fact-ids: Name FStar.Sequence.Base.take_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(349,36-350,43); use=FStar.Sequence.Base.fsti(349,36-350,43)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_530758dbb0ba1d484373525421a7f98a @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_c217b8f10ad798870898534d567c4f97 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_530758dbb0ba1d484373525421a7f98a @u1 @x2) @x0))
    :qid interpretation_Tm_abs_530758dbb0ba1d484373525421a7f98a))
  :named interpretation_Tm_abs_530758dbb0ba1d484373525421a7f98a))
; interpretation_Tm_abs_556ab7ab1e52a957c45672d87ed311e8
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(463,24-465,37); use=FStar.Sequence.Base.fsti(463,24-465,37)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_556ab7ab1e52a957c45672d87ed311e8 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_7e05f2d5a5129f3c06c43e09003184b9 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_556ab7ab1e52a957c45672d87ed311e8 @u1) @x0))
    :qid interpretation_Tm_abs_556ab7ab1e52a957c45672d87ed311e8))
  :named interpretation_Tm_abs_556ab7ab1e52a957c45672d87ed311e8))
; interpretation_Tm_abs_5ab85dc9a0f1d91e16b4edecb270a19e
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(426,36-428,50); use=FStar.Sequence.Base.fsti(426,36-428,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_5ab85dc9a0f1d91e16b4edecb270a19e @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_a8f2386133b8a4d267ad299f11e2eff1 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_5ab85dc9a0f1d91e16b4edecb270a19e @u1 @x2) @x0))
    :qid interpretation_Tm_abs_5ab85dc9a0f1d91e16b4edecb270a19e))
  :named interpretation_Tm_abs_5ab85dc9a0f1d91e16b4edecb270a19e))
; interpretation_Tm_abs_5b0af2a1c600c23397bd9d829ce73620
;;; Fact-ids: Name FStar.Sequence.Base.build_contains_equiv_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(274,36-275,56); use=FStar.Sequence.Base.fsti(274,36-275,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_5b0af2a1c600c23397bd9d829ce73620 @u1 @x2) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_37206327e5cf6912d430e1af86a052b1 @x2 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_5b0af2a1c600c23397bd9d829ce73620 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_5b0af2a1c600c23397bd9d829ce73620))
  :named interpretation_Tm_abs_5b0af2a1c600c23397bd9d829ce73620))
; interpretation_Tm_abs_5e78151d7301297d71545b00b99d1755
;;; Fact-ids: Name FStar.Sequence.Base.take_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(546,36-547,31); use=FStar.Sequence.Base.fsti(546,36-547,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_5e78151d7301297d71545b00b99d1755 @u1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_Equality Prims.int @x0 (BoxInt 0)))
      (Prims.eq2
       @u1
       (FStar.Sequence.Base.seq @u1 @x2)
       (FStar.Sequence.Base.take @u1 @x2 @x3 @x0)
       (FStar.Sequence.Base.empty @u1 @x2))))
    :pattern ((ApplyTT (Tm_abs_5e78151d7301297d71545b00b99d1755 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_5e78151d7301297d71545b00b99d1755))
  :named interpretation_Tm_abs_5e78151d7301297d71545b00b99d1755))
; interpretation_Tm_abs_5f54611748f16fa67cb919aa85e273bb
;;; Fact-ids: Name FStar.Sequence.Base.take_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(349,24-350,43); use=FStar.Sequence.Base.fsti(349,24-350,43)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_5f54611748f16fa67cb919aa85e273bb @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_530758dbb0ba1d484373525421a7f98a @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_5f54611748f16fa67cb919aa85e273bb @u1) @x0))
    :qid interpretation_Tm_abs_5f54611748f16fa67cb919aa85e273bb))
  :named interpretation_Tm_abs_5f54611748f16fa67cb919aa85e273bb))
; interpretation_Tm_abs_60a5e4ff4d5b4a5d7fe79d2e2974c1f0
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(426,53-428,50); use=FStar.Sequence.Base.fsti(426,53-428,50)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_60a5e4ff4d5b4a5d7fe79d2e2974c1f0 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_AmpAmp
        (Prims.op_LessThan @x1 @x0)
        (Prims.op_LessThanOrEqual @x0 (FStar.Sequence.Base.length @u2 @x3 @x4))))
      (Prims.eq2
       @u2
       (FStar.Sequence.Base.seq @u2 @x3)
       (FStar.Sequence.Base.take @u2 @x3 (FStar.Sequence.Base.update @u2 @x3 @x4 @x1 @x5) @x0)
       (FStar.Sequence.Base.update @u2 @x3 (FStar.Sequence.Base.take @u2 @x3 @x4 @x0) @x1 @x5))))
    :pattern ((ApplyTT (Tm_abs_60a5e4ff4d5b4a5d7fe79d2e2974c1f0 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_60a5e4ff4d5b4a5d7fe79d2e2974c1f0))
  :named interpretation_Tm_abs_60a5e4ff4d5b4a5d7fe79d2e2974c1f0))
; interpretation_Tm_abs_6165a8c8ae37ad9a45154b0fd0623966
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(299,60-301,83); use=FStar.Sequence.Base.fsti(299,60-301,83)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_6165a8c8ae37ad9a45154b0fd0623966 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_iff
      (FStar.Sequence.Base.contains @u2 @x1 (FStar.Sequence.Base.drop @u2 @x1 @x3 @x4) @x0)
      (Prims.l_Exists U_zero Prims.nat (Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653 @x4 @u2 @x1 @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_6165a8c8ae37ad9a45154b0fd0623966 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_6165a8c8ae37ad9a45154b0fd0623966))
  :named interpretation_Tm_abs_6165a8c8ae37ad9a45154b0fd0623966))
; interpretation_Tm_abs_6321ebe28421a66eb05066f6944ded6c
;;; Fact-ids: Name FStar.Sequence.Base.drop_index_offset_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(398,45-400,68); use=FStar.Sequence.Base.fsti(398,45-400,68)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6321ebe28421a66eb05066f6944ded6c @u1 @x2 @x3) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_96792c5777f7fa46c8f5fca86cb30c51 @x0 @u1 @x2 @x3)))
    :pattern ((ApplyTT (Tm_abs_6321ebe28421a66eb05066f6944ded6c @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_6321ebe28421a66eb05066f6944ded6c))
  :named interpretation_Tm_abs_6321ebe28421a66eb05066f6944ded6c))
; interpretation_Tm_abs_64aa22b2c983112b763b0cb478d22dd3
;;; Fact-ids: Name FStar.Sequence.Base.length_zero_implies_empty_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(165,24-165,83); use=FStar.Sequence.Base.fsti(165,24-165,83)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_64aa22b2c983112b763b0cb478d22dd3 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_940318dac7c9fbeb9235d3c706dcc951 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_64aa22b2c983112b763b0cb478d22dd3 @u1) @x0))
    :qid interpretation_Tm_abs_64aa22b2c983112b763b0cb478d22dd3))
  :named interpretation_Tm_abs_64aa22b2c983112b763b0cb478d22dd3))
; interpretation_Tm_abs_65b424fe635f03728a0a355c8501d87e
;;; Fact-ids: Name FStar.Sequence.Base.append_take_drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(528,24-529,80); use=FStar.Sequence.Base.fsti(528,24-529,80)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_65b424fe635f03728a0a355c8501d87e @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_3fa0ad8b26c83a3c13c48a1994dd3194 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_65b424fe635f03728a0a355c8501d87e @u1) @x0))
    :qid interpretation_Tm_abs_65b424fe635f03728a0a355c8501d87e))
  :named interpretation_Tm_abs_65b424fe635f03728a0a355c8501d87e))
; interpretation_Tm_abs_66bbee83506544a8138fef5619f415b9
;;; Fact-ids: Name FStar.Sequence.Base.drop_index_offset_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(398,24-400,68); use=FStar.Sequence.Base.fsti(398,24-400,68)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_66bbee83506544a8138fef5619f415b9 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_8440569061514a0025d171368b61c6a7 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_66bbee83506544a8138fef5619f415b9 @u1) @x0))
    :qid interpretation_Tm_abs_66bbee83506544a8138fef5619f415b9))
  :named interpretation_Tm_abs_66bbee83506544a8138fef5619f415b9))
; interpretation_Tm_abs_6c48df9c39f9a0742957bb80259acd6b
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(286,24-288,82); use=FStar.Sequence.Base.fsti(286,24-288,82)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_6c48df9c39f9a0742957bb80259acd6b @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_3d6c4ade4f10fee97b2484384d37b647 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_6c48df9c39f9a0742957bb80259acd6b @u1) @x0))
    :qid interpretation_Tm_abs_6c48df9c39f9a0742957bb80259acd6b))
  :named interpretation_Tm_abs_6c48df9c39f9a0742957bb80259acd6b))
; interpretation_Tm_abs_6da5fcb3535a6ceba4e0a7f3074522bb
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,36-194,59); use=FStar.Sequence.Base.fsti(191,36-194,59)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_6da5fcb3535a6ceba4e0a7f3074522bb @u1 @x2) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_95c6a6821f6329719244f46e2ba9aa8a @x2 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_6da5fcb3535a6ceba4e0a7f3074522bb @u1 @x2) @x0))
    :qid interpretation_Tm_abs_6da5fcb3535a6ceba4e0a7f3074522bb))
  :named interpretation_Tm_abs_6da5fcb3535a6ceba4e0a7f3074522bb))
; interpretation_Tm_abs_70280b6c57e696921cb5cfdce2479e09
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(475,24-476,62); use=FStar.Sequence.Base.fsti(475,24-476,62)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_70280b6c57e696921cb5cfdce2479e09 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_1151c47a1d95c0c6ca34be1d50a8d6e0 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_70280b6c57e696921cb5cfdce2479e09 @u1) @x0))
    :qid interpretation_Tm_abs_70280b6c57e696921cb5cfdce2479e09))
  :named interpretation_Tm_abs_70280b6c57e696921cb5cfdce2479e09))
; interpretation_Tm_abs_74cf89a5d1d287cea6f264d7eb30944a
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(299,24-301,83); use=FStar.Sequence.Base.fsti(299,24-301,83)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_74cf89a5d1d287cea6f264d7eb30944a @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_05b275bd502bbe5a76125f9dc399ddf3 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_74cf89a5d1d287cea6f264d7eb30944a @u1) @x0))
    :qid interpretation_Tm_abs_74cf89a5d1d287cea6f264d7eb30944a))
  :named interpretation_Tm_abs_74cf89a5d1d287cea6f264d7eb30944a))
; interpretation_Tm_abs_77e3f799c45ca981ff495ec46bfdabc8
;;; Fact-ids: Name FStar.Sequence.Base.take_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(513,36-514,50); use=FStar.Sequence.Base.fsti(513,36-514,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_77e3f799c45ca981ff495ec46bfdabc8 @u1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThan @x0 (FStar.Sequence.Base.length @u1 @x2 @x3)))
      (Prims.precedes
       U_zero
       U_zero
       Prims.nat
       Prims.nat
       (FStar.Sequence.Base.length @u1 @x2 (FStar.Sequence.Base.take @u1 @x2 @x3 @x0))
       (FStar.Sequence.Base.length @u1 @x2 @x3))))
    :pattern ((ApplyTT (Tm_abs_77e3f799c45ca981ff495ec46bfdabc8 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_77e3f799c45ca981ff495ec46bfdabc8))
  :named interpretation_Tm_abs_77e3f799c45ca981ff495ec46bfdabc8))
; interpretation_Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037
;;; Fact-ids: Name FStar.Sequence.Base.append_sums_lengths_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(202,24-203,49); use=FStar.Sequence.Base.fsti(202,24-203,49)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_1f2dda945a978075dcf33fe073bd9975 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037 @u1) @x0))
    :qid interpretation_Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037))
  :named interpretation_Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037))
; interpretation_Tm_abs_7ab6fce5c4b735583e2db5ac4372cb18
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(231,59-232,36); use=FStar.Sequence.Base.fsti(231,59-232,36)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_7ab6fce5c4b735583e2db5ac4372cb18 @x1 @u2 @x3 @x4) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.nat
       (FStar.Sequence.Base.length @u2 @x1 (FStar.Sequence.Base.update @u2 @x1 @x3 @x4 @x0))
       (FStar.Sequence.Base.length @u2 @x1 @x3))))
    :pattern ((ApplyTT (Tm_abs_7ab6fce5c4b735583e2db5ac4372cb18 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_7ab6fce5c4b735583e2db5ac4372cb18))
  :named interpretation_Tm_abs_7ab6fce5c4b735583e2db5ac4372cb18))
; interpretation_Tm_abs_7d7c2308853335e5f6a27bb57b44091c
;;; Fact-ids: Name FStar.Sequence.Base.build_increments_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(181,36-182,37); use=FStar.Sequence.Base.fsti(181,36-182,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_7d7c2308853335e5f6a27bb57b44091c @u1 @x2) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_e11cb38afa46b88ced180231820f25f0 @x2 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_7d7c2308853335e5f6a27bb57b44091c @u1 @x2) @x0))
    :qid interpretation_Tm_abs_7d7c2308853335e5f6a27bb57b44091c))
  :named interpretation_Tm_abs_7d7c2308853335e5f6a27bb57b44091c))
; interpretation_Tm_abs_7e05f2d5a5129f3c06c43e09003184b9
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(463,36-465,37); use=FStar.Sequence.Base.fsti(463,36-465,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_7e05f2d5a5129f3c06c43e09003184b9 @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_163806e326ca2b51f157df11d49a36da @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_7e05f2d5a5129f3c06c43e09003184b9 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_7e05f2d5a5129f3c06c43e09003184b9))
  :named interpretation_Tm_abs_7e05f2d5a5129f3c06c43e09003184b9))
; interpretation_Tm_abs_7fa1a79b8eccc2c1d7b124b4bc05c797
;;; Fact-ids: Name FStar.Sequence.Base.append_then_take_or_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(413,36-415,73); use=FStar.Sequence.Base.fsti(413,36-415,73)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_7fa1a79b8eccc2c1d7b124b4bc05c797 @u1 @x2) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x2)
      (Tm_abs_1bf2820421acd7ed210c109892ba34d9 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_7fa1a79b8eccc2c1d7b124b4bc05c797 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_7fa1a79b8eccc2c1d7b124b4bc05c797))
  :named interpretation_Tm_abs_7fa1a79b8eccc2c1d7b124b4bc05c797))
; interpretation_Tm_abs_8440569061514a0025d171368b61c6a7
;;; Fact-ids: Name FStar.Sequence.Base.drop_index_offset_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(398,36-400,68); use=FStar.Sequence.Base.fsti(398,36-400,68)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_8440569061514a0025d171368b61c6a7 @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_6321ebe28421a66eb05066f6944ded6c @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_8440569061514a0025d171368b61c6a7 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_8440569061514a0025d171368b61c6a7))
  :named interpretation_Tm_abs_8440569061514a0025d171368b61c6a7))
; interpretation_Tm_abs_86473cec78b2ecfc16387058cf9f8d0e
;;; Fact-ids: Name FStar.Sequence.Base.empty_doesnt_contain_anything_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(265,24-265,79); use=FStar.Sequence.Base.fsti(265,24-265,79)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_86473cec78b2ecfc16387058cf9f8d0e @u1) @x0)
     (Prims.l_Forall @u1 @x0 (Tm_abs_43f22e9132fb58a8711b38c8198c2c68 @x0 @u1)))
    :pattern ((ApplyTT (Tm_abs_86473cec78b2ecfc16387058cf9f8d0e @u1) @x0))
    :qid interpretation_Tm_abs_86473cec78b2ecfc16387058cf9f8d0e))
  :named interpretation_Tm_abs_86473cec78b2ecfc16387058cf9f8d0e))
; interpretation_Tm_abs_8656d0aba98f76ebb9ef7d8a5d647368
;;; Fact-ids: Name FStar.Sequence.Base.take_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(513,36-514,50); use=FStar.Sequence.Base.fsti(513,36-514,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_8656d0aba98f76ebb9ef7d8a5d647368 @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_77e3f799c45ca981ff495ec46bfdabc8 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_8656d0aba98f76ebb9ef7d8a5d647368 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_8656d0aba98f76ebb9ef7d8a5d647368))
  :named interpretation_Tm_abs_8656d0aba98f76ebb9ef7d8a5d647368))
; interpretation_Tm_abs_8794469bccccb773071734484935a62f
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,37-223,78); use=FStar.Sequence.Base.fsti(220,37-223,78)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_8794469bccccb773071734484935a62f @u1 @x2) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x2)
      (Tm_abs_9965cdfdd50a12cba25658da3720da53 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_8794469bccccb773071734484935a62f @u1 @x2) @x0))
    :qid interpretation_Tm_abs_8794469bccccb773071734484935a62f))
  :named interpretation_Tm_abs_8794469bccccb773071734484935a62f))
; interpretation_Tm_abs_89bea7ef285f273994c80cbba3bda413
;;; Fact-ids: Name FStar.Sequence.Base.singleton_length_one_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(172,24-172,88); use=FStar.Sequence.Base.fsti(172,24-172,88)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_89bea7ef285f273994c80cbba3bda413 @u1) @x0)
     (Prims.l_Forall @u1 @x0 (Tm_abs_b365421ac8f75adba6fb2bdaadd991c0 @x0 @u1)))
    :pattern ((ApplyTT (Tm_abs_89bea7ef285f273994c80cbba3bda413 @u1) @x0))
    :qid interpretation_Tm_abs_89bea7ef285f273994c80cbba3bda413))
  :named interpretation_Tm_abs_89bea7ef285f273994c80cbba3bda413))
; interpretation_Tm_abs_8ab219905b6c2f98afdea0d8a2581dda
;;; Fact-ids: Name FStar.Sequence.Base.drop_then_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(556,45-557,61); use=FStar.Sequence.Base.fsti(556,45-557,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_8ab219905b6c2f98afdea0d8a2581dda @u1 @x2 @x3) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_25eae9a1fe222cc6d05eb9258c224c9a @x0 @u1 @x2 @x3)))
    :pattern ((ApplyTT (Tm_abs_8ab219905b6c2f98afdea0d8a2581dda @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_8ab219905b6c2f98afdea0d8a2581dda))
  :named interpretation_Tm_abs_8ab219905b6c2f98afdea0d8a2581dda))
; interpretation_Tm_abs_8bc5af8684eff111cd1ad6357c930d7f
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(286,60-288,82); use=FStar.Sequence.Base.fsti(286,60-288,82)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_8bc5af8684eff111cd1ad6357c930d7f @x1 @u2 @x3 @x4) @x0)
     (Prims.l_iff
      (FStar.Sequence.Base.contains @u2 @x1 (FStar.Sequence.Base.take @u2 @x1 @x3 @x4) @x0)
      (Prims.l_Exists U_zero Prims.nat (Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a @x4 @u2 @x1 @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_8bc5af8684eff111cd1ad6357c930d7f @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_8bc5af8684eff111cd1ad6357c930d7f))
  :named interpretation_Tm_abs_8bc5af8684eff111cd1ad6357c930d7f))
; interpretation_Tm_abs_8d358181fb543677b26f55a7904e4031
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,24-223,78); use=FStar.Sequence.Base.fsti(220,24-223,78)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_8d358181fb543677b26f55a7904e4031 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_8794469bccccb773071734484935a62f @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_8d358181fb543677b26f55a7904e4031 @u1) @x0))
    :qid interpretation_Tm_abs_8d358181fb543677b26f55a7904e4031))
  :named interpretation_Tm_abs_8d358181fb543677b26f55a7904e4031))
; interpretation_Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(301,4-301,83); use=FStar.Sequence.Base.fsti(301,4-301,83)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (Prims.b2t
       (Prims.op_AmpAmp
        (Prims.op_LessThanOrEqual @x1 @x0)
        (Prims.op_LessThan @x0 (FStar.Sequence.Base.length @u2 @x3 @x4))))
      (Prims.eq2 @u2 @x3 (FStar.Sequence.Base.index @u2 @x3 @x4 @x0) @x5)))
    :pattern ((ApplyTT (Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653))
  :named interpretation_Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653))
; interpretation_Tm_abs_940318dac7c9fbeb9235d3c706dcc951
;;; Fact-ids: Name FStar.Sequence.Base.length_zero_implies_empty_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(165,24-165,83); use=FStar.Sequence.Base.fsti(165,24-165,83)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_940318dac7c9fbeb9235d3c706dcc951 @u1 @x2) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_Equality Prims.int (FStar.Sequence.Base.length @u1 @x2 @x0) (BoxInt 0)))
      (Prims.eq2 @u1 (FStar.Sequence.Base.seq @u1 @x2) @x0 (FStar.Sequence.Base.empty @u1 @x2))))
    :pattern ((ApplyTT (Tm_abs_940318dac7c9fbeb9235d3c706dcc951 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_940318dac7c9fbeb9235d3c706dcc951))
  :named interpretation_Tm_abs_940318dac7c9fbeb9235d3c706dcc951))
; interpretation_Tm_abs_95ad888ae7effdf97daaf92bebe22cb9
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(312,24-316,60); use=FStar.Sequence.Base.fsti(312,24-316,60)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_95ad888ae7effdf97daaf92bebe22cb9 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_bd4c70377a2e59797e271c793ecd7b5f @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_95ad888ae7effdf97daaf92bebe22cb9 @u1) @x0))
    :qid interpretation_Tm_abs_95ad888ae7effdf97daaf92bebe22cb9))
  :named interpretation_Tm_abs_95ad888ae7effdf97daaf92bebe22cb9))
; interpretation_Tm_abs_95c6a6821f6329719244f46e2ba9aa8a
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,44-194,59); use=FStar.Sequence.Base.fsti(191,44-194,59)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_95c6a6821f6329719244f46e2ba9aa8a @x1 @u2 @x3) @x0)
     (Prims.l_Forall
      U_zero
      (Tm_refine_a469932a9415ae1262add82d475afe2e @u2 @x1 @x3 @x0)
      (Tm_abs_d73f1cd6462221ff682dd00327afd6b2 @u2 @x1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_95c6a6821f6329719244f46e2ba9aa8a @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_95c6a6821f6329719244f46e2ba9aa8a))
  :named interpretation_Tm_abs_95c6a6821f6329719244f46e2ba9aa8a))
; interpretation_Tm_abs_96792c5777f7fa46c8f5fca86cb30c51
;;; Fact-ids: Name FStar.Sequence.Base.drop_index_offset_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(398,45-400,68); use=FStar.Sequence.Base.fsti(398,45-400,68)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_96792c5777f7fa46c8f5fca86cb30c51 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_AmpAmp
        (Prims.op_LessThanOrEqual @x1 @x0)
        (Prims.op_LessThan @x0 (FStar.Sequence.Base.length @u2 @x3 @x4))))
      (Prims.eq2
       @u2
       @x3
       (FStar.Sequence.Base.index
        @u2
        @x3
        (FStar.Sequence.Base.drop @u2 @x3 @x4 @x1)
        (Prims.op_Subtraction @x0 @x1))
       (FStar.Sequence.Base.index @u2 @x3 @x4 @x0))))
    :pattern ((ApplyTT (Tm_abs_96792c5777f7fa46c8f5fca86cb30c51 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_96792c5777f7fa46c8f5fca86cb30c51))
  :named interpretation_Tm_abs_96792c5777f7fa46c8f5fca86cb30c51))
; interpretation_Tm_abs_9965cdfdd50a12cba25658da3720da53
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,50-223,78); use=FStar.Sequence.Base.fsti(220,50-223,78)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_9965cdfdd50a12cba25658da3720da53 @u1 @x2 @x3) @x0)
     (Prims.l_Forall
      U_zero
      (Tm_refine_ab942e165deda51058c658372e5bc9fd @u1 @x2 @x3 @x0)
      (Tm_abs_23022bb4b3afe68f0d0ef55ef7d16e5c @u1 @x2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_9965cdfdd50a12cba25658da3720da53 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_9965cdfdd50a12cba25658da3720da53))
  :named interpretation_Tm_abs_9965cdfdd50a12cba25658da3720da53))
; interpretation_Tm_abs_9972f1508e792e8287662a25b07152b3
;;; Fact-ids: Name FStar.Sequence.Base.take_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(546,36-547,31); use=FStar.Sequence.Base.fsti(546,36-547,31)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_9972f1508e792e8287662a25b07152b3 @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_5e78151d7301297d71545b00b99d1755 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_9972f1508e792e8287662a25b07152b3 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_9972f1508e792e8287662a25b07152b3))
  :named interpretation_Tm_abs_9972f1508e792e8287662a25b07152b3))
; interpretation_Tm_abs_9adfac6f43f92f35f2e1270e8c846999
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,67-246,59); use=FStar.Sequence.Base.fsti(242,67-246,59)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_9adfac6f43f92f35f2e1270e8c846999 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall
      U_zero
      (Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae @u2 @x1 @x3 @x4 @x0)
      (Tm_abs_c114f2f2f32cfb6201d399c955a2f6fe @u2 @x1 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_9adfac6f43f92f35f2e1270e8c846999 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_9adfac6f43f92f35f2e1270e8c846999))
  :named interpretation_Tm_abs_9adfac6f43f92f35f2e1270e8c846999))
; interpretation_Tm_abs_9d94edcb77915b61ad1f5d7b495a65d3
;;; Fact-ids: Name FStar.Sequence.Base.drop_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(372,36-374,54); use=FStar.Sequence.Base.fsti(372,36-374,54)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_9d94edcb77915b61ad1f5d7b495a65d3 @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_3742d8b903757a0a84a57d79ddbd78fe @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_9d94edcb77915b61ad1f5d7b495a65d3 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_9d94edcb77915b61ad1f5d7b495a65d3))
  :named interpretation_Tm_abs_9d94edcb77915b61ad1f5d7b495a65d3))
; interpretation_Tm_abs_9ead8e6cde55e30081a5ecd79dade35b
;;; Fact-ids: Name FStar.Sequence.Base.index_into_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(385,24-387,62); use=FStar.Sequence.Base.fsti(385,24-387,62)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_9ead8e6cde55e30081a5ecd79dade35b @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_d22878a91510741da92072afcad2619b @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_9ead8e6cde55e30081a5ecd79dade35b @u1) @x0))
    :qid interpretation_Tm_abs_9ead8e6cde55e30081a5ecd79dade35b))
  :named interpretation_Tm_abs_9ead8e6cde55e30081a5ecd79dade35b))
; interpretation_Tm_abs_9f5c2f6307be795fceb49c4d3977cca5
;;; Fact-ids: Name FStar.Sequence.Base.drop_then_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(556,24-557,61); use=FStar.Sequence.Base.fsti(556,24-557,61)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_9f5c2f6307be795fceb49c4d3977cca5 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_bb55345ae9f4b3b6d8e1d2899ea4a492 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_9f5c2f6307be795fceb49c4d3977cca5 @u1) @x0))
    :qid interpretation_Tm_abs_9f5c2f6307be795fceb49c4d3977cca5))
  :named interpretation_Tm_abs_9f5c2f6307be795fceb49c4d3977cca5))
; interpretation_Tm_abs_a2956f6222d1cd552e85c7df67ba2e4b
;;; Fact-ids: Name FStar.Sequence.Base.append_sums_lengths_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(202,37-203,49); use=FStar.Sequence.Base.fsti(202,37-203,49)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_a2956f6222d1cd552e85c7df67ba2e4b @u1 @x2 @x3) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.int
       (FStar.Sequence.Base.length @u1 @x2 (FStar.Sequence.Base.append @u1 @x2 @x3 @x0))
       (Prims.op_Addition
        (FStar.Sequence.Base.length @u1 @x2 @x3)
        (FStar.Sequence.Base.length @u1 @x2 @x0)))))
    :pattern ((ApplyTT (Tm_abs_a2956f6222d1cd552e85c7df67ba2e4b @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_a2956f6222d1cd552e85c7df67ba2e4b))
  :named interpretation_Tm_abs_a2956f6222d1cd552e85c7df67ba2e4b))
; interpretation_Tm_abs_a29c14cc8769b5fc8264273c81750697
;;; Fact-ids: Name FStar.Sequence.Base.build_contains_equiv_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(274,24-275,56); use=FStar.Sequence.Base.fsti(274,24-275,56)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_a29c14cc8769b5fc8264273c81750697 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_5b0af2a1c600c23397bd9d829ce73620 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_a29c14cc8769b5fc8264273c81750697 @u1) @x0))
    :qid interpretation_Tm_abs_a29c14cc8769b5fc8264273c81750697))
  :named interpretation_Tm_abs_a29c14cc8769b5fc8264273c81750697))
; interpretation_Tm_abs_a33febf114cfaf3ad847528c12555a33
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(463,53-465,37); use=FStar.Sequence.Base.fsti(463,53-465,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_a33febf114cfaf3ad847528c12555a33 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_a7151e66227271dd8bafe834a04e48a3 @x3 @u2 @x1 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_a33febf114cfaf3ad847528c12555a33 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_a33febf114cfaf3ad847528c12555a33))
  :named interpretation_Tm_abs_a33febf114cfaf3ad847528c12555a33))
; interpretation_Tm_abs_a5a5595c8a20ba0bc0036f82e0d5ba1b
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(286,60-288,82); use=FStar.Sequence.Base.fsti(286,60-288,82)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_a5a5595c8a20ba0bc0036f82e0d5ba1b @u1 @x2 @x3) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_8bc5af8684eff111cd1ad6357c930d7f @x2 @u1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_a5a5595c8a20ba0bc0036f82e0d5ba1b @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_a5a5595c8a20ba0bc0036f82e0d5ba1b))
  :named interpretation_Tm_abs_a5a5595c8a20ba0bc0036f82e0d5ba1b))
; interpretation_Tm_abs_a5e642002be72df1dc34d516e38cf44c
;;; Fact-ids: Name FStar.Sequence.Base.drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(500,36-501,56); use=FStar.Sequence.Base.fsti(500,36-501,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_a5e642002be72df1dc34d516e38cf44c @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_faebc5593fb1c46f4d9612d8ea592369 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_a5e642002be72df1dc34d516e38cf44c @u1 @x2) @x0))
    :qid interpretation_Tm_abs_a5e642002be72df1dc34d516e38cf44c))
  :named interpretation_Tm_abs_a5e642002be72df1dc34d516e38cf44c))
; interpretation_Tm_abs_a6dcd6e059edf66d2111e3d4d17f0b56
;;; Fact-ids: Name FStar.Sequence.Base.index_into_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(385,45-387,62); use=FStar.Sequence.Base.fsti(385,45-387,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_a6dcd6e059edf66d2111e3d4d17f0b56 @u1 @x2 @x3) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_0547a0b7a41ddd08a4dee7e0e4528800 @u1 @x2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_a6dcd6e059edf66d2111e3d4d17f0b56 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_a6dcd6e059edf66d2111e3d4d17f0b56))
  :named interpretation_Tm_abs_a6dcd6e059edf66d2111e3d4d17f0b56))
; interpretation_Tm_abs_a710644814e219739b2e48a7dc52af1c
;;; Fact-ids: Name FStar.Sequence.Base.append_take_drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(528,45-529,80); use=FStar.Sequence.Base.fsti(528,45-529,80)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_a710644814e219739b2e48a7dc52af1c @u1 @x2 @x3) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_529cc047b7fe0d013db7fc528d950c3a @x0 @u1 @x2 @x3)))
    :pattern ((ApplyTT (Tm_abs_a710644814e219739b2e48a7dc52af1c @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_a710644814e219739b2e48a7dc52af1c))
  :named interpretation_Tm_abs_a710644814e219739b2e48a7dc52af1c))
; interpretation_Tm_abs_a7151e66227271dd8bafe834a04e48a3
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(463,53-465,37); use=FStar.Sequence.Base.fsti(463,53-465,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_a7151e66227271dd8bafe834a04e48a3 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_AmpAmp
        (Prims.op_LessThan @x1 @x0)
        (Prims.op_LessThanOrEqual @x0 (FStar.Sequence.Base.length @u2 @x3 @x4))))
      (Prims.eq2
       @u2
       (FStar.Sequence.Base.seq @u2 @x3)
       (FStar.Sequence.Base.drop @u2 @x3 (FStar.Sequence.Base.update @u2 @x3 @x4 @x1 @x5) @x0)
       (FStar.Sequence.Base.drop @u2 @x3 @x4 @x0))))
    :pattern ((ApplyTT (Tm_abs_a7151e66227271dd8bafe834a04e48a3 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_a7151e66227271dd8bafe834a04e48a3))
  :named interpretation_Tm_abs_a7151e66227271dd8bafe834a04e48a3))
; interpretation_Tm_abs_a8f2386133b8a4d267ad299f11e2eff1
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(426,45-428,50); use=FStar.Sequence.Base.fsti(426,45-428,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_a8f2386133b8a4d267ad299f11e2eff1 @u1 @x2 @x3) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_4e1d22fbb8c9897184de820b62c02550 @x2 @u1 @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_a8f2386133b8a4d267ad299f11e2eff1 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_a8f2386133b8a4d267ad299f11e2eff1))
  :named interpretation_Tm_abs_a8f2386133b8a4d267ad299f11e2eff1))
; interpretation_Tm_abs_ad23239788dfa9c2d0ac96e4055e5ebb
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(231,59-232,36); use=FStar.Sequence.Base.fsti(231,59-232,36)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_ad23239788dfa9c2d0ac96e4055e5ebb @u1 @x2 @x3) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_7ab6fce5c4b735583e2db5ac4372cb18 @x2 @u1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_ad23239788dfa9c2d0ac96e4055e5ebb @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_ad23239788dfa9c2d0ac96e4055e5ebb))
  :named interpretation_Tm_abs_ad23239788dfa9c2d0ac96e4055e5ebb))
; interpretation_Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(315,6-316,60); use=FStar.Sequence.Base.fsti(315,6-316,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_AmpAmp
        (Prims.op_LessThanOrEqual (BoxInt 0) @x0)
        (Prims.op_LessThan @x0 (FStar.Sequence.Base.length @u1 @x2 @x4))))
      (Prims.eq2
       @u1
       @x2
       (FStar.Sequence.Base.index @u1 @x2 @x4 @x0)
       (FStar.Sequence.Base.index @u1 @x2 @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4))
  :named interpretation_Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4))
; interpretation_Tm_abs_aff2503f3f1830a0fe74775c7c9762e9
;;; Fact-ids: Name FStar.Sequence.Base.index_into_take_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(362,45-364,62); use=FStar.Sequence.Base.fsti(362,45-364,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_aff2503f3f1830a0fe74775c7c9762e9 @u1 @x2 @x3) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_38047181deb5d94353d248ded165b7c7 @x0 @u1 @x2 @x3)))
    :pattern ((ApplyTT (Tm_abs_aff2503f3f1830a0fe74775c7c9762e9 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_aff2503f3f1830a0fe74775c7c9762e9))
  :named interpretation_Tm_abs_aff2503f3f1830a0fe74775c7c9762e9))
; interpretation_Tm_abs_b365421ac8f75adba6fb2bdaadd991c0
;;; Fact-ids: Name FStar.Sequence.Base.singleton_length_one_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(172,24-172,88); use=FStar.Sequence.Base.fsti(172,24-172,88)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (=
     (ApplyTT (Tm_abs_b365421ac8f75adba6fb2bdaadd991c0 @x1 @u2) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.int
       (FStar.Sequence.Base.length @u2 @x1 (FStar.Sequence.Base.singleton @u2 @x1 @x0))
       (BoxInt 1))))
    :pattern ((ApplyTT (Tm_abs_b365421ac8f75adba6fb2bdaadd991c0 @x1 @u2) @x0))
    :qid interpretation_Tm_abs_b365421ac8f75adba6fb2bdaadd991c0))
  :named interpretation_Tm_abs_b365421ac8f75adba6fb2bdaadd991c0))
; interpretation_Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c
;;; Fact-ids: Name FStar.Sequence.Base.take_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(546,24-547,31); use=FStar.Sequence.Base.fsti(546,24-547,31)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_9972f1508e792e8287662a25b07152b3 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c @u1) @x0))
    :qid interpretation_Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c))
  :named interpretation_Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c))
; interpretation_Tm_abs_b6ad043746e3284562da8f78a0dabfe2
;;; Fact-ids: Name FStar.Sequence.Base.drop_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(537,36-538,27); use=FStar.Sequence.Base.fsti(537,36-538,27)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_b6ad043746e3284562da8f78a0dabfe2 @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_32496a3b09f953599fe1c9eea11881e1 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_b6ad043746e3284562da8f78a0dabfe2 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_b6ad043746e3284562da8f78a0dabfe2))
  :named interpretation_Tm_abs_b6ad043746e3284562da8f78a0dabfe2))
; interpretation_Tm_abs_b98ffc521d5e3891c5620ece7724af20
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(337,37-341,52); use=FStar.Sequence.Base.fsti(337,37-341,52)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_b98ffc521d5e3891c5620ece7724af20 @u1 @x2 @x3) @x0)
     (Prims.l_iff
      (FStar.Sequence.Base.is_prefix @u1 @x2 @x3 @x0)
      (Prims.l_and
       (Prims.b2t
        (Prims.op_LessThanOrEqual
         (FStar.Sequence.Base.length @u1 @x2 @x3)
         (FStar.Sequence.Base.length @u1 @x2 @x0)))
       (Prims.l_Forall U_zero Prims.nat (Tm_abs_35b18bb466d94cee8611661b19248d4a @u1 @x2 @x3 @x0)))))
    :pattern ((ApplyTT (Tm_abs_b98ffc521d5e3891c5620ece7724af20 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_b98ffc521d5e3891c5620ece7724af20))
  :named interpretation_Tm_abs_b98ffc521d5e3891c5620ece7724af20))
; interpretation_Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee
;;; Fact-ids: Name FStar.Sequence.Base.drop_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(537,24-538,27); use=FStar.Sequence.Base.fsti(537,24-538,27)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_b6ad043746e3284562da8f78a0dabfe2 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee @u1) @x0))
    :qid interpretation_Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee))
  :named interpretation_Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee))
; interpretation_Tm_abs_bb55345ae9f4b3b6d8e1d2899ea4a492
;;; Fact-ids: Name FStar.Sequence.Base.drop_then_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(556,36-557,61); use=FStar.Sequence.Base.fsti(556,36-557,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_bb55345ae9f4b3b6d8e1d2899ea4a492 @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_8ab219905b6c2f98afdea0d8a2581dda @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_bb55345ae9f4b3b6d8e1d2899ea4a492 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_bb55345ae9f4b3b6d8e1d2899ea4a492))
  :named interpretation_Tm_abs_bb55345ae9f4b3b6d8e1d2899ea4a492))
; interpretation_Tm_abs_bd076f603bdbc752dd7141c3c98628d6
;;; Fact-ids: Name FStar.Sequence.Base.take_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(513,24-514,50); use=FStar.Sequence.Base.fsti(513,24-514,50)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_bd076f603bdbc752dd7141c3c98628d6 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_8656d0aba98f76ebb9ef7d8a5d647368 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_bd076f603bdbc752dd7141c3c98628d6 @u1) @x0))
    :qid interpretation_Tm_abs_bd076f603bdbc752dd7141c3c98628d6))
  :named interpretation_Tm_abs_bd076f603bdbc752dd7141c3c98628d6))
; interpretation_Tm_abs_bd4c70377a2e59797e271c793ecd7b5f
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(312,37-316,60); use=FStar.Sequence.Base.fsti(312,37-316,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_bd4c70377a2e59797e271c793ecd7b5f @u1 @x2) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x2)
      (Tm_abs_ff275cefdc7be6ac33ed76e6f974d79a @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_bd4c70377a2e59797e271c793ecd7b5f @u1 @x2) @x0))
    :qid interpretation_Tm_abs_bd4c70377a2e59797e271c793ecd7b5f))
  :named interpretation_Tm_abs_bd4c70377a2e59797e271c793ecd7b5f))
; interpretation_Tm_abs_c0cba7049519767a6ec86ec02f484121
;;; Fact-ids: Name FStar.Sequence.Base.index_into_singleton_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(210,24-211,31); use=FStar.Sequence.Base.fsti(210,24-211,31)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (=
     (ApplyTT (Tm_abs_c0cba7049519767a6ec86ec02f484121 @x1 @u2) @x0)
     (Prims.eq2
      @u2
      @x1
      (FStar.Sequence.Base.index @u2 @x1 (FStar.Sequence.Base.singleton @u2 @x1 @x0) (BoxInt 0))
      @x0))
    :pattern ((ApplyTT (Tm_abs_c0cba7049519767a6ec86ec02f484121 @x1 @u2) @x0))
    :qid interpretation_Tm_abs_c0cba7049519767a6ec86ec02f484121))
  :named interpretation_Tm_abs_c0cba7049519767a6ec86ec02f484121))
; interpretation_Tm_abs_c114f2f2f32cfb6201d399c955a2f6fe
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,67-246,59); use=FStar.Sequence.Base.fsti(242,67-246,59)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_c114f2f2f32cfb6201d399c955a2f6fe @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThan @x0 (FStar.Sequence.Base.length @u1 @x2 @x3)))
      (Prims.l_and
       (Prims.l_imp
        (Prims.b2t
         (Prims.op_Equality (Tm_refine_338a0a8d84a4ff0eaabaf3609619fd6a @u1 @x2 @x3 @x4 @x5) @x4 @x0))
        (Prims.eq2
         @u1
         @x2
         (FStar.Sequence.Base.index @u1 @x2 (FStar.Sequence.Base.update @u1 @x2 @x3 @x4 @x5) @x0)
         @x5))
       (Prims.l_imp
        (Prims.b2t
         (Prims.op_disEquality
          (Tm_refine_7ff6b523b1cbb229223bd81cf1303a87 @u1 @x2 @x3 @x4 @x5)
          @x4
          @x0))
        (Prims.eq2
         @u1
         @x2
         (FStar.Sequence.Base.index @u1 @x2 (FStar.Sequence.Base.update @u1 @x2 @x3 @x4 @x5) @x0)
         (FStar.Sequence.Base.index @u1 @x2 @x3 @x0))))))
    :pattern ((ApplyTT (Tm_abs_c114f2f2f32cfb6201d399c955a2f6fe @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_c114f2f2f32cfb6201d399c955a2f6fe))
  :named interpretation_Tm_abs_c114f2f2f32cfb6201d399c955a2f6fe))
; interpretation_Tm_abs_c1e53a2c41a859287b57cbda24e18e37
;;; Fact-ids: Name FStar.Sequence.Base.element_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(490,24-491,47); use=FStar.Sequence.Base.fsti(490,24-491,47)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_c1e53a2c41a859287b57cbda24e18e37 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_de12274bef9bca92fc298854919d6033 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_c1e53a2c41a859287b57cbda24e18e37 @u1) @x0))
    :qid interpretation_Tm_abs_c1e53a2c41a859287b57cbda24e18e37))
  :named interpretation_Tm_abs_c1e53a2c41a859287b57cbda24e18e37))
; interpretation_Tm_abs_c217b8f10ad798870898534d567c4f97
;;; Fact-ids: Name FStar.Sequence.Base.take_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(349,36-350,43); use=FStar.Sequence.Base.fsti(349,36-350,43)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_c217b8f10ad798870898534d567c4f97 @u1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThanOrEqual @x0 (FStar.Sequence.Base.length @u1 @x2 @x3)))
      (Prims.b2t
       (Prims.op_Equality
        Prims.nat
        (FStar.Sequence.Base.length @u1 @x2 (FStar.Sequence.Base.take @u1 @x2 @x3 @x0))
        @x0))))
    :pattern ((ApplyTT (Tm_abs_c217b8f10ad798870898534d567c4f97 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_c217b8f10ad798870898534d567c4f97))
  :named interpretation_Tm_abs_c217b8f10ad798870898534d567c4f97))
; interpretation_Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(288,4-288,82); use=FStar.Sequence.Base.fsti(288,4-288,82)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.l_and
      (Prims.l_and
       (Prims.b2t (Prims.op_LessThan @x0 @x1))
       (Prims.b2t (Prims.op_LessThan @x0 (FStar.Sequence.Base.length @u2 @x3 @x4))))
      (Prims.eq2 @u2 @x3 (FStar.Sequence.Base.index @u2 @x3 @x4 @x0) @x5)))
    :pattern ((ApplyTT (Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a))
  :named interpretation_Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a))
; interpretation_Tm_abs_c84e5cc8abb5d1d4e77c86591dfe8a4c
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(475,44-476,62); use=FStar.Sequence.Base.fsti(475,44-476,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_c84e5cc8abb5d1d4e77c86591dfe8a4c @u1 @x2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_LessThanOrEqual @x0 (FStar.Sequence.Base.length @u1 @x2 @x3)))
      (Prims.eq2
       @u1
       (FStar.Sequence.Base.seq @u1 @x2)
       (FStar.Sequence.Base.drop @u1 @x2 (FStar.Sequence.Base.build @u1 @x2 @x3 @x4) @x0)
       (FStar.Sequence.Base.build @u1 @x2 (FStar.Sequence.Base.drop @u1 @x2 @x3 @x0) @x4))))
    :pattern ((ApplyTT (Tm_abs_c84e5cc8abb5d1d4e77c86591dfe8a4c @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_c84e5cc8abb5d1d4e77c86591dfe8a4c))
  :named interpretation_Tm_abs_c84e5cc8abb5d1d4e77c86591dfe8a4c))
; interpretation_Tm_abs_cd0a6c034c477e0204c9914ff3e2142e
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(450,45-452,56); use=FStar.Sequence.Base.fsti(450,45-452,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_cd0a6c034c477e0204c9914ff3e2142e @u1 @x2 @x3) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_35539c5642d9f42cc134fab540dd470b @x2 @u1 @x0 @x3)))
    :pattern ((ApplyTT (Tm_abs_cd0a6c034c477e0204c9914ff3e2142e @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_cd0a6c034c477e0204c9914ff3e2142e))
  :named interpretation_Tm_abs_cd0a6c034c477e0204c9914ff3e2142e))
; interpretation_Tm_abs_d0f10085d08445dbfe5ffedb31b98f42
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(437,24-439,37); use=FStar.Sequence.Base.fsti(437,24-439,37)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_d0f10085d08445dbfe5ffedb31b98f42 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_46c2f10008cabfdc19a17a45d77ae776 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_d0f10085d08445dbfe5ffedb31b98f42 @u1) @x0))
    :qid interpretation_Tm_abs_d0f10085d08445dbfe5ffedb31b98f42))
  :named interpretation_Tm_abs_d0f10085d08445dbfe5ffedb31b98f42))
; interpretation_Tm_abs_d22878a91510741da92072afcad2619b
;;; Fact-ids: Name FStar.Sequence.Base.index_into_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(385,36-387,62); use=FStar.Sequence.Base.fsti(385,36-387,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_d22878a91510741da92072afcad2619b @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_a6dcd6e059edf66d2111e3d4d17f0b56 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_d22878a91510741da92072afcad2619b @u1 @x2) @x0))
    :qid interpretation_Tm_abs_d22878a91510741da92072afcad2619b))
  :named interpretation_Tm_abs_d22878a91510741da92072afcad2619b))
; interpretation_Tm_abs_d498c597f803acdee7a21fc346f300cf
;;; Fact-ids: Name FStar.Sequence.Base.append_then_take_or_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(413,48-415,73); use=FStar.Sequence.Base.fsti(413,48-415,73)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d498c597f803acdee7a21fc346f300cf @u1 @x2 @x3 @x4) @x0)
     (Prims.l_imp
      (Prims.b2t (Prims.op_Equality Prims.nat @x0 (FStar.Sequence.Base.length @u1 @x2 @x3)))
      (Prims.l_and
       (Prims.eq2
        @u1
        (FStar.Sequence.Base.seq @u1 @x2)
        (FStar.Sequence.Base.take @u1 @x2 (FStar.Sequence.Base.append @u1 @x2 @x3 @x4) @x0)
        @x3)
       (Prims.eq2
        @u1
        (FStar.Sequence.Base.seq @u1 @x2)
        (FStar.Sequence.Base.drop @u1 @x2 (FStar.Sequence.Base.append @u1 @x2 @x3 @x4) @x0)
        @x4))))
    :pattern ((ApplyTT (Tm_abs_d498c597f803acdee7a21fc346f300cf @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d498c597f803acdee7a21fc346f300cf))
  :named interpretation_Tm_abs_d498c597f803acdee7a21fc346f300cf))
; interpretation_Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea
;;; Fact-ids: Name FStar.Sequence.Base.index_into_singleton_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(210,24-211,31); use=FStar.Sequence.Base.fsti(210,24-211,31)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea @u1) @x0)
     (Prims.l_Forall @u1 @x0 (Tm_abs_c0cba7049519767a6ec86ec02f484121 @x0 @u1)))
    :pattern ((ApplyTT (Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea @u1) @x0))
    :qid interpretation_Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea))
  :named interpretation_Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea))
; interpretation_Tm_abs_d73f1cd6462221ff682dd00327afd6b2
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,44-194,59); use=FStar.Sequence.Base.fsti(191,44-194,59)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_d73f1cd6462221ff682dd00327afd6b2 @u1 @x2 @x3 @x4) @x0)
     (Prims.l_and
      (Prims.l_imp
       (Prims.b2t (Prims.op_Equality Prims.nat @x0 (FStar.Sequence.Base.length @u1 @x2 @x3)))
       (Prims.eq2
        @u1
        @x2
        (FStar.Sequence.Base.index @u1 @x2 (FStar.Sequence.Base.build @u1 @x2 @x3 @x4) @x0)
        @x4))
      (Prims.l_imp
       (Prims.b2t (Prims.op_disEquality Prims.nat @x0 (FStar.Sequence.Base.length @u1 @x2 @x3)))
       (Prims.eq2
        @u1
        @x2
        (FStar.Sequence.Base.index @u1 @x2 (FStar.Sequence.Base.build @u1 @x2 @x3 @x4) @x0)
        (FStar.Sequence.Base.index @u1 @x2 @x3 @x0)))))
    :pattern ((ApplyTT (Tm_abs_d73f1cd6462221ff682dd00327afd6b2 @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_d73f1cd6462221ff682dd00327afd6b2))
  :named interpretation_Tm_abs_d73f1cd6462221ff682dd00327afd6b2))
; interpretation_Tm_abs_d92f5ae918ff8257c4ef99a370103dd6
;;; Fact-ids: Name FStar.Sequence.Base.extensionality_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(324,24-325,24); use=FStar.Sequence.Base.fsti(324,24-325,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_d92f5ae918ff8257c4ef99a370103dd6 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_4b38e8771f80643b2dc6e12f74a1057c @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_d92f5ae918ff8257c4ef99a370103dd6 @u1) @x0))
    :qid interpretation_Tm_abs_d92f5ae918ff8257c4ef99a370103dd6))
  :named interpretation_Tm_abs_d92f5ae918ff8257c4ef99a370103dd6))
; interpretation_Tm_abs_dafdd1e772dbd3045ee9b2be1b5978d1
;;; Fact-ids: Name FStar.Sequence.Base.index_into_take_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(362,36-364,62); use=FStar.Sequence.Base.fsti(362,36-364,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_dafdd1e772dbd3045ee9b2be1b5978d1 @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_aff2503f3f1830a0fe74775c7c9762e9 @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_dafdd1e772dbd3045ee9b2be1b5978d1 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_dafdd1e772dbd3045ee9b2be1b5978d1))
  :named interpretation_Tm_abs_dafdd1e772dbd3045ee9b2be1b5978d1))
; interpretation_Tm_abs_de12274bef9bca92fc298854919d6033
;;; Fact-ids: Name FStar.Sequence.Base.element_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(490,36-491,47); use=FStar.Sequence.Base.fsti(490,36-491,47)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_de12274bef9bca92fc298854919d6033 @u1 @x2) @x0)
     (Prims.l_Forall U_zero Prims.nat (Tm_abs_431f1bb3b516852ea68e0e6ab7eee31e @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_de12274bef9bca92fc298854919d6033 @u1 @x2) @x0))
    :qid interpretation_Tm_abs_de12274bef9bca92fc298854919d6033))
  :named interpretation_Tm_abs_de12274bef9bca92fc298854919d6033))
; interpretation_Tm_abs_de8bc80a281335391bd3fab6d1ea8fa2
;;; Fact-ids: Name FStar.Sequence.Base.extensionality_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(324,36-325,24); use=FStar.Sequence.Base.fsti(324,36-325,24)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_de8bc80a281335391bd3fab6d1ea8fa2 @u1 @x2 @x3) @x0)
     (Prims.l_imp
      (FStar.Sequence.Base.equal @u1 @x2 @x3 @x0)
      (Prims.eq2 @u1 (FStar.Sequence.Base.seq @u1 @x2) @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_de8bc80a281335391bd3fab6d1ea8fa2 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_de8bc80a281335391bd3fab6d1ea8fa2))
  :named interpretation_Tm_abs_de8bc80a281335391bd3fab6d1ea8fa2))
; interpretation_Tm_abs_e11cb38afa46b88ced180231820f25f0
;;; Fact-ids: Name FStar.Sequence.Base.build_increments_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(181,36-182,37); use=FStar.Sequence.Base.fsti(181,36-182,37)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_e11cb38afa46b88ced180231820f25f0 @x1 @u2 @x3) @x0)
     (Prims.b2t
      (Prims.op_Equality
       Prims.int
       (FStar.Sequence.Base.length @u2 @x1 (FStar.Sequence.Base.build @u2 @x1 @x3 @x0))
       (Prims.op_Addition (BoxInt 1) (FStar.Sequence.Base.length @u2 @x1 @x3)))))
    :pattern ((ApplyTT (Tm_abs_e11cb38afa46b88ced180231820f25f0 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_e11cb38afa46b88ced180231820f25f0))
  :named interpretation_Tm_abs_e11cb38afa46b88ced180231820f25f0))
; interpretation_Tm_abs_e396a48c039bce289ea22703129920ea
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(231,36-232,36); use=FStar.Sequence.Base.fsti(231,36-232,36)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_e396a48c039bce289ea22703129920ea @u1 @x2) @x0)
     (Prims.l_Forall
      U_zero
      (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u1 @x2 @x0)
      (Tm_abs_ad23239788dfa9c2d0ac96e4055e5ebb @u1 @x2 @x0)))
    :pattern ((ApplyTT (Tm_abs_e396a48c039bce289ea22703129920ea @u1 @x2) @x0))
    :qid interpretation_Tm_abs_e396a48c039bce289ea22703129920ea))
  :named interpretation_Tm_abs_e396a48c039bce289ea22703129920ea))
; interpretation_Tm_abs_e67749f29f6687f5dd07bc5e74b5fffe
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,59-246,59); use=FStar.Sequence.Base.fsti(242,59-246,59)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_e67749f29f6687f5dd07bc5e74b5fffe @u1 @x2 @x3) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_9adfac6f43f92f35f2e1270e8c846999 @x2 @u1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_e67749f29f6687f5dd07bc5e74b5fffe @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_e67749f29f6687f5dd07bc5e74b5fffe))
  :named interpretation_Tm_abs_e67749f29f6687f5dd07bc5e74b5fffe))
; interpretation_Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(256,22-256,91); use=FStar.Sequence.Base.fsti(256,22-256,91)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d @u1 @x2 @x3 @x4) @x0)
     (Prims.l_and
      (Prims.b2t (Prims.op_LessThan @x0 (FStar.Sequence.Base.length @u1 @x2 @x3)))
      (Prims.eq2 @u1 @x2 (FStar.Sequence.Base.index @u1 @x2 @x3 @x0) @x4)))
    :pattern ((ApplyTT (Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d))
  :named interpretation_Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d))
; interpretation_Tm_abs_ec0a291bfe14c019921de1fd4fe0cb8d
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(255,36-256,91); use=FStar.Sequence.Base.fsti(255,36-256,91)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_ec0a291bfe14c019921de1fd4fe0cb8d @x1 @u2 @x3) @x0)
     (Prims.l_iff
      (FStar.Sequence.Base.contains @u2 @x1 @x3 @x0)
      (Prims.l_Exists U_zero Prims.nat (Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d @u2 @x1 @x3 @x0))))
    :pattern ((ApplyTT (Tm_abs_ec0a291bfe14c019921de1fd4fe0cb8d @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_ec0a291bfe14c019921de1fd4fe0cb8d))
  :named interpretation_Tm_abs_ec0a291bfe14c019921de1fd4fe0cb8d))
; interpretation_Tm_abs_f44affb4b17b0be7dc6eba354f798d4c
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(255,24-256,91); use=FStar.Sequence.Base.fsti(255,24-256,91)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_f44affb4b17b0be7dc6eba354f798d4c @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_1c5479f9bcf19a8dcfe9bee1b9ee17fb @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_f44affb4b17b0be7dc6eba354f798d4c @u1) @x0))
    :qid interpretation_Tm_abs_f44affb4b17b0be7dc6eba354f798d4c))
  :named interpretation_Tm_abs_f44affb4b17b0be7dc6eba354f798d4c))
; interpretation_Tm_abs_fa388bd14d1f37066c80a0239ba94b12
;;; Fact-ids: Name FStar.Sequence.Base.append_then_take_or_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(413,24-415,73); use=FStar.Sequence.Base.fsti(413,24-415,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (=
     (ApplyTT (Tm_abs_fa388bd14d1f37066c80a0239ba94b12 @u1) @x0)
     (Prims.l_Forall
      @u1
      (FStar.Sequence.Base.seq @u1 @x0)
      (Tm_abs_7fa1a79b8eccc2c1d7b124b4bc05c797 @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_fa388bd14d1f37066c80a0239ba94b12 @u1) @x0))
    :qid interpretation_Tm_abs_fa388bd14d1f37066c80a0239ba94b12))
  :named interpretation_Tm_abs_fa388bd14d1f37066c80a0239ba94b12))
; interpretation_Tm_abs_faebc5593fb1c46f4d9612d8ea592369
;;; Fact-ids: Name FStar.Sequence.Base.drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(500,36-501,56); use=FStar.Sequence.Base.fsti(500,36-501,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_faebc5593fb1c46f4d9612d8ea592369 @u1 @x2 @x3) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_AmpAmp
        (Prims.op_LessThan (BoxInt 0) @x0)
        (Prims.op_LessThanOrEqual @x0 (FStar.Sequence.Base.length @u1 @x2 @x3))))
      (Prims.precedes
       @u1
       @u1
       (FStar.Sequence.Base.seq @u1 @x2)
       (FStar.Sequence.Base.seq @u1 @x2)
       (FStar.Sequence.Base.rank
        @u1
        (FStar.Sequence.Base.seq @u1 @x2)
        (FStar.Sequence.Base.drop @u1 @x2 @x3 @x0))
       (FStar.Sequence.Base.rank @u1 (FStar.Sequence.Base.seq @u1 @x2) @x3))))
    :pattern ((ApplyTT (Tm_abs_faebc5593fb1c46f4d9612d8ea592369 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_faebc5593fb1c46f4d9612d8ea592369))
  :named interpretation_Tm_abs_faebc5593fb1c46f4d9612d8ea592369))
; interpretation_Tm_abs_fdfdaa4d1129c117bdc941c29a8ffcf1
;;; Fact-ids: Name FStar.Sequence.Base.rank_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(481,24-481,61); use=FStar.Sequence.Base.fsti(481,24-481,61)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (=
     (ApplyTT (Tm_abs_fdfdaa4d1129c117bdc941c29a8ffcf1 @x1 @u2) @x0)
     (Prims.eq2 @u2 @x1 (FStar.Sequence.Base.rank @u2 @x1 @x0) @x0))
    :pattern ((ApplyTT (Tm_abs_fdfdaa4d1129c117bdc941c29a8ffcf1 @x1 @u2) @x0))
    :qid interpretation_Tm_abs_fdfdaa4d1129c117bdc941c29a8ffcf1))
  :named interpretation_Tm_abs_fdfdaa4d1129c117bdc941c29a8ffcf1))
; interpretation_Tm_abs_fe6e2d90dbe9654ec9c9320dcd50c702
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(299,60-301,83); use=FStar.Sequence.Base.fsti(299,60-301,83)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_fe6e2d90dbe9654ec9c9320dcd50c702 @u1 @x2 @x3) @x0)
     (Prims.l_Forall @u1 @x2 (Tm_abs_6165a8c8ae37ad9a45154b0fd0623966 @x2 @u1 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_fe6e2d90dbe9654ec9c9320dcd50c702 @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_fe6e2d90dbe9654ec9c9320dcd50c702))
  :named interpretation_Tm_abs_fe6e2d90dbe9654ec9c9320dcd50c702))
; interpretation_Tm_abs_ff275cefdc7be6ac33ed76e6f974d79a
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(312,37-316,60); use=FStar.Sequence.Base.fsti(312,37-316,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_ff275cefdc7be6ac33ed76e6f974d79a @u1 @x2 @x3) @x0)
     (Prims.l_iff
      (FStar.Sequence.Base.equal @u1 @x2 @x3 @x0)
      (Prims.l_and
       (Prims.eq2
        U_zero
        Prims.nat
        (FStar.Sequence.Base.length @u1 @x2 @x3)
        (FStar.Sequence.Base.length @u1 @x2 @x0))
       (Prims.l_Forall
        U_zero
        (Tm_refine_221b0a3a230a2592e694ffc5985b3be4 @u1 @x2 @x0 @x3)
        (Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4 @u1 @x2 @x0 @x3)))))
    :pattern ((ApplyTT (Tm_abs_ff275cefdc7be6ac33ed76e6f974d79a @u1 @x2 @x3) @x0))
    :qid interpretation_Tm_abs_ff275cefdc7be6ac33ed76e6f974d79a))
  :named interpretation_Tm_abs_ff275cefdc7be6ac33ed76e6f974d79a))
; kinding_Tm_arrow_02fee3dbfef7fc557baf388528a92704
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(286,36-286,59); use=FStar.Sequence.Base.fsti(286,36-286,59)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_02fee3dbfef7fc557baf388528a92704 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_02fee3dbfef7fc557baf388528a92704 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_02fee3dbfef7fc557baf388528a92704))
  :named kinding_Tm_arrow_02fee3dbfef7fc557baf388528a92704))
; kinding_Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2
;;; Fact-ids: Name FStar.Sequence.Base.equal; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(123,16-123,48); use=FStar.Sequence.Base.fsti(123,16-123,48)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2))
  :named kinding_Tm_arrow_11bb7ce8332864e42cd3e98aa052c8b2))
; kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! (HasType Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6 (Tm_type U_zero))
  :named kinding_Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6))
; kinding_Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a
;;; Fact-ids: Name Prims.hasEq; Namespace Prims
(assert
 (! ;; def=Prims.fst(86,13-86,30); use=Prims.fst(86,13-86,30)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a))
  :named kinding_Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a))
; kinding_Tm_arrow_78db7a73878259478f25351c0588909c
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(231,36-231,58); use=FStar.Sequence.Base.fsti(231,36-231,58)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_78db7a73878259478f25351c0588909c @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_78db7a73878259478f25351c0588909c @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_78db7a73878259478f25351c0588909c))
  :named kinding_Tm_arrow_78db7a73878259478f25351c0588909c))
; kinding_Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb
;;; Fact-ids: Name FStar.Sequence.Base.index; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,12-72,57); use=FStar.Sequence.Base.fsti(72,16-72,63)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb))
  :named kinding_Tm_arrow_7b08984d1cfacd8bfc9e070191bcdeeb))
; kinding_Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3
;;; Fact-ids: Name FStar.Sequence.Base.append; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(90,17-90,51); use=FStar.Sequence.Base.fsti(90,17-90,51)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3))
  :named kinding_Tm_arrow_8655a7f2e2b7cf45cb5a18fc57b422f3))
; kinding_Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3
;;; Fact-ids: Name FStar.Sequence.Base.build; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(81,12-81,46); use=FStar.Sequence.Base.fsti(81,16-81,46)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3))
  :named kinding_Tm_arrow_a35ab8f47c8f05a0bc838768106b60f3))
; kinding_Tm_arrow_a9d31fb8fc716299b4b825461ca17355
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,50-220,85); use=FStar.Sequence.Base.fsti(220,50-220,85)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_a9d31fb8fc716299b4b825461ca17355 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_a9d31fb8fc716299b4b825461ca17355 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_a9d31fb8fc716299b4b825461ca17355))
  :named kinding_Tm_arrow_a9d31fb8fc716299b4b825461ca17355))
; kinding_Tm_arrow_af8958e51b2f2b506113cd526fbdb451
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,67-242,102); use=FStar.Sequence.Base.fsti(242,67-242,102)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_af8958e51b2f2b506113cd526fbdb451 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_af8958e51b2f2b506113cd526fbdb451 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_af8958e51b2f2b506113cd526fbdb451))
  :named kinding_Tm_arrow_af8958e51b2f2b506113cd526fbdb451))
; kinding_Tm_arrow_b9f150a8197c4d7cba8da04e80ae965a
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,44-191,76); use=FStar.Sequence.Base.fsti(191,44-191,76)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_b9f150a8197c4d7cba8da04e80ae965a @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_b9f150a8197c4d7cba8da04e80ae965a @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_b9f150a8197c4d7cba8da04e80ae965a))
  :named kinding_Tm_arrow_b9f150a8197c4d7cba8da04e80ae965a))
; kinding_Tm_arrow_debc1828a95e5cf0c41bbd9af33389c1
;;; Fact-ids: Name FStar.Sequence.Permutation.index_fun; Namespace FStar.Sequence.Permutation
(assert
 (! ;; def=FStar.Sequence.Permutation.fsti(40,29-40,81); use=FStar.Sequence.Permutation.fsti(40,29-40,81)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_debc1828a95e5cf0c41bbd9af33389c1 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_debc1828a95e5cf0c41bbd9af33389c1 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_debc1828a95e5cf0c41bbd9af33389c1))
  :named kinding_Tm_arrow_debc1828a95e5cf0c41bbd9af33389c1))
; kinding_Tm_arrow_e5823aae16550686cee617452906b4b6
;;; Fact-ids: Name FStar.Sequence.Base.length_zero_implies_empty_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(165,28-165,34); use=FStar.Sequence.Base.fsti(165,24-165,35)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_e5823aae16550686cee617452906b4b6))
  :named kinding_Tm_arrow_e5823aae16550686cee617452906b4b6))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; kinding_Tm_arrow_f5160ef1b10f61eb63515552a3aaf88c
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Base.fsti(315,14-315,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_f5160ef1b10f61eb63515552a3aaf88c @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_f5160ef1b10f61eb63515552a3aaf88c @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_f5160ef1b10f61eb63515552a3aaf88c))
  :named kinding_Tm_arrow_f5160ef1b10f61eb63515552a3aaf88c))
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
; not interpretation
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! (forall ((@x0 Term))
   (! (iff (not (Valid @x0)) (Valid (Prims.l_not @x0)))
    :pattern ((Prims.l_not @x0))
    :qid l_not-interp))
  :named l_not-interp))
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(500,2-501,56); use=FStar.Sequence.Base.fsti(500,2-501,56)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_22069a172c56fc0ceb788d820e7b177e @u0)))
     ;; def=FStar.Sequence.Base.fsti(500,2-501,56); use=FStar.Sequence.Base.fsti(500,2-501,56)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThan (BoxInt 0) @x3))
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(501,31-501,56); use=FStar.Sequence.Base.fsti(501,31-501,56)
        (Valid
         ;; def=FStar.Sequence.Base.fsti(501,31-501,56); use=FStar.Sequence.Base.fsti(501,31-501,56)
         (Prims.precedes
          @u0
          @u0
          (FStar.Sequence.Base.seq @u0 @x1)
          (FStar.Sequence.Base.seq @u0 @x1)
          (FStar.Sequence.Base.rank
           @u0
           (FStar.Sequence.Base.seq @u0 @x1)
           (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3))
          (FStar.Sequence.Base.rank @u0 (FStar.Sequence.Base.seq @u0 @x1) @x2))))
       :pattern
        ((FStar.Sequence.Base.rank
          @u0
          (FStar.Sequence.Base.seq @u0 @x1)
          (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3)))
       :qid l_quant_interp_0bcbbc2a72f6113773be0d887bf2c30c.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_22069a172c56fc0ceb788d820e7b177e @u0))))
    :qid l_quant_interp_0bcbbc2a72f6113773be0d887bf2c30c))
  :named l_quant_interp_0bcbbc2a72f6113773be0d887bf2c30c))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.take_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(513,2-514,50); use=FStar.Sequence.Base.fsti(513,2-514,50)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_bd076f603bdbc752dd7141c3c98628d6 @u0)))
     ;; def=FStar.Sequence.Base.fsti(513,2-514,50); use=FStar.Sequence.Base.fsti(513,2-514,50)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(514,4-514,16); use=FStar.Sequence.Base.fsti(514,4-514,16)
         (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(514,21-514,50); use=FStar.Sequence.Base.fsti(514,21-514,50)
        (Valid
         ;; def=FStar.Sequence.Base.fsti(514,21-514,50); use=FStar.Sequence.Base.fsti(514,21-514,50)
         (Prims.precedes
          U_zero
          U_zero
          Prims.nat
          Prims.nat
          (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3))
          (FStar.Sequence.Base.length @u0 @x1 @x2))))
       :pattern ((FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3)))
       :qid l_quant_interp_12a6aea7340f4eedc5c4d74c76de3655.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_bd076f603bdbc752dd7141c3c98628d6 @u0))))
    :qid l_quant_interp_12a6aea7340f4eedc5c4d74c76de3655))
  :named l_quant_interp_12a6aea7340f4eedc5c4d74c76de3655))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.index_into_singleton_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(210,2-211,31); use=FStar.Sequence.Base.fsti(210,2-211,31)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea @u0)))
     ;; def=FStar.Sequence.Base.fsti(210,2-211,31); use=FStar.Sequence.Base.fsti(210,2-211,31)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
        ;; def=FStar.Sequence.Base.fsti(211,5-211,31); use=FStar.Sequence.Base.fsti(211,5-211,31)
        (=
         (FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.singleton @u0 @x1 @x2) (BoxInt 0))
         @x2))
       :pattern
        ((FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.singleton @u0 @x1 @x2) (BoxInt 0)))
       :qid l_quant_interp_16f651b82cf0cdecc29c15dd4ea10aa8.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea @u0))))
    :qid l_quant_interp_16f651b82cf0cdecc29c15dd4ea10aa8))
  :named l_quant_interp_16f651b82cf0cdecc29c15dd4ea10aa8))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(286,2-288,82); use=FStar.Sequence.Base.fsti(286,2-288,82)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_6c48df9c39f9a0742957bb80259acd6b @u0)))
     ;; def=FStar.Sequence.Base.fsti(286,2-288,82); use=FStar.Sequence.Base.fsti(286,2-288,82)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u0 @x1 @x2))
         (HasType @x4 @x1))
        ;; def=FStar.Sequence.Base.fsti(287,4-288,82); use=FStar.Sequence.Base.fsti(287,4-288,82)
        (iff
         ;; def=FStar.Sequence.Base.fsti(287,4-287,25); use=FStar.Sequence.Base.fsti(287,4-287,25)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(287,4-287,25); use=FStar.Sequence.Base.fsti(287,4-287,25)
          (FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3) @x4))
         ;; def=FStar.Sequence.Base.fsti(288,4-288,82); use=FStar.Sequence.Base.fsti(288,4-288,82)
         (exists ((@x5 Term))
          (! (and
            (HasType @x5 Prims.nat)
            ;; def=FStar.Sequence.Base.fsti(288,42-288,47); use=FStar.Sequence.Base.fsti(288,42-288,47)
            (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 @x3))
            ;; def=FStar.Sequence.Base.fsti(288,51-288,63); use=FStar.Sequence.Base.fsti(288,51-288,63)
            (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2)))
            ;; def=FStar.Sequence.Base.fsti(288,67-288,81); use=FStar.Sequence.Base.fsti(288,67-288,81)
            (= (FStar.Sequence.Base.index @u0 @x1 @x2 @x5) @x4))
           :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x5))
           :qid l_quant_interp_284a4efd8ff2a1a41cc52e3971f28b56.2))))
       :pattern
        ((FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3) @x4))
       :qid l_quant_interp_284a4efd8ff2a1a41cc52e3971f28b56.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_6c48df9c39f9a0742957bb80259acd6b @u0))))
    :qid l_quant_interp_284a4efd8ff2a1a41cc52e3971f28b56))
  :named l_quant_interp_284a4efd8ff2a1a41cc52e3971f28b56))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(256,22-256,91); use=FStar.Sequence.Base.fsti(256,22-256,91)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Exists U_zero Prims.nat (Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d @u0 @x1 @x2 @x3)))
     ;; def=FStar.Sequence.Base.fsti(256,22-256,91); use=FStar.Sequence.Base.fsti(256,22-256,91)
     (exists ((@x4 Term))
      (! (and
        (HasType @x4 Prims.nat)
        ;; def=FStar.Sequence.Base.fsti(256,60-256,72); use=FStar.Sequence.Base.fsti(256,60-256,72)
        (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2)))
        ;; def=FStar.Sequence.Base.fsti(256,76-256,90); use=FStar.Sequence.Base.fsti(256,76-256,90)
        (= (FStar.Sequence.Base.index @u0 @x1 @x2 @x4) @x3))
       :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x4))
       :qid l_quant_interp_2dd9a201c2f33cdd844912c99a246a4f.1)))
    :pattern
     ((Valid
       (Prims.l_Exists U_zero Prims.nat (Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d @u0 @x1 @x2 @x3))))
    :qid l_quant_interp_2dd9a201c2f33cdd844912c99a246a4f))
  :named l_quant_interp_2dd9a201c2f33cdd844912c99a246a4f))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(312,2-316,60); use=FStar.Sequence.Base.fsti(312,2-316,60)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_95ad888ae7effdf97daaf92bebe22cb9 @u0)))
     ;; def=FStar.Sequence.Base.fsti(312,2-316,60); use=FStar.Sequence.Base.fsti(312,2-316,60)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1)))
        ;; def=FStar.Sequence.Base.fsti(313,4-316,60); use=FStar.Sequence.Base.fsti(313,4-316,60)
        (iff
         ;; def=FStar.Sequence.Base.fsti(313,4-313,15); use=FStar.Sequence.Base.fsti(313,4-313,15)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(313,4-313,15); use=FStar.Sequence.Base.fsti(313,4-313,15)
          (FStar.Sequence.Base.equal @u0 @x1 @x2 @x3))
         ;; def=FStar.Sequence.Base.fsti(314,4-316,60); use=FStar.Sequence.Base.fsti(314,4-316,60)
         (and
          ;; def=FStar.Sequence.Base.fsti(314,4-314,26); use=FStar.Sequence.Base.fsti(314,4-314,26)
          (= (FStar.Sequence.Base.length @u0 @x1 @x2) (FStar.Sequence.Base.length @u0 @x1 @x3))
          ;; def=FStar.Sequence.Base.fsti(315,6-316,60); use=FStar.Sequence.Base.fsti(315,6-316,60)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 (Tm_refine_221b0a3a230a2592e694ffc5985b3be4 @u0 @x1 @x3 @x2))
              (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) @x4))
              (BoxBool_proj_0 (Prims.op_LessThan @x4 (FStar.Sequence.Base.length @u0 @x1 @x2))))
             ;; def=FStar.Sequence.Base.fsti(316,35-316,59); use=FStar.Sequence.Base.fsti(316,35-316,59)
             (=
              (FStar.Sequence.Base.index @u0 @x1 @x2 @x4)
              (FStar.Sequence.Base.index @u0 @x1 @x3 @x4)))
            :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x4))
            :pattern ((FStar.Sequence.Base.index @u0 @x1 @x3 @x4))
            :qid l_quant_interp_3c7f883c0ad9a4f1f7616717d46a60f2.2)))))
       :pattern ((FStar.Sequence.Base.equal @u0 @x1 @x2 @x3))
       :qid l_quant_interp_3c7f883c0ad9a4f1f7616717d46a60f2.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_95ad888ae7effdf97daaf92bebe22cb9 @u0))))
    :qid l_quant_interp_3c7f883c0ad9a4f1f7616717d46a60f2))
  :named l_quant_interp_3c7f883c0ad9a4f1f7616717d46a60f2))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.drop_index_offset_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(398,2-400,68); use=FStar.Sequence.Base.fsti(398,2-400,68)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_66bbee83506544a8138fef5619f415b9 @u0)))
     ;; def=FStar.Sequence.Base.fsti(398,2-400,68); use=FStar.Sequence.Base.fsti(398,2-400,68)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         (HasType @x4 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x4))
         (BoxBool_proj_0 (Prims.op_LessThan @x4 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(400,31-400,68); use=FStar.Sequence.Base.fsti(400,31-400,68)
        (=
         (FStar.Sequence.Base.index
          @u0
          @x1
          (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3)
          (Prims.op_Subtraction @x4 @x3))
         (FStar.Sequence.Base.index @u0 @x1 @x2 @x4)))
       :pattern
        ((FStar.Sequence.Base.index @u0 @x1 @x2 @x4) (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3))
       :qid l_quant_interp_4262fbb8ee9ea808f4cb1d82badfac18.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_66bbee83506544a8138fef5619f415b9 @u0))))
    :qid l_quant_interp_4262fbb8ee9ea808f4cb1d82badfac18))
  :named l_quant_interp_4262fbb8ee9ea808f4cb1d82badfac18))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(299,2-301,83); use=FStar.Sequence.Base.fsti(299,2-301,83)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_74cf89a5d1d287cea6f264d7eb30944a @u0)))
     ;; def=FStar.Sequence.Base.fsti(299,2-301,83); use=FStar.Sequence.Base.fsti(299,2-301,83)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u0 @x1 @x2))
         (HasType @x4 @x1))
        ;; def=FStar.Sequence.Base.fsti(300,4-301,83); use=FStar.Sequence.Base.fsti(300,4-301,83)
        (iff
         ;; def=FStar.Sequence.Base.fsti(300,4-300,25); use=FStar.Sequence.Base.fsti(300,4-300,25)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(300,4-300,25); use=FStar.Sequence.Base.fsti(300,4-300,25)
          (FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3) @x4))
         ;; def=FStar.Sequence.Base.fsti(301,4-301,83); use=FStar.Sequence.Base.fsti(301,4-301,83)
         (exists ((@x5 Term))
          (! (and
            (HasType @x5 Prims.nat)
            (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 @x5))
            (BoxBool_proj_0 (Prims.op_LessThan @x5 (FStar.Sequence.Base.length @u0 @x1 @x2)))
            ;; def=FStar.Sequence.Base.fsti(301,68-301,82); use=FStar.Sequence.Base.fsti(301,68-301,82)
            (= (FStar.Sequence.Base.index @u0 @x1 @x2 @x5) @x4))
           :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x5))
           :qid l_quant_interp_45d6067e130897682072f62391cabcad.2))))
       :pattern
        ((FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3) @x4))
       :qid l_quant_interp_45d6067e130897682072f62391cabcad.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_74cf89a5d1d287cea6f264d7eb30944a @u0))))
    :qid l_quant_interp_45d6067e130897682072f62391cabcad))
  :named l_quant_interp_45d6067e130897682072f62391cabcad))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(315,6-316,60); use=FStar.Sequence.Base.fsti(315,6-316,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Tm_refine_221b0a3a230a2592e694ffc5985b3be4 @u0 @x1 @x2 @x3)
       (Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4 @u0 @x1 @x2 @x3)))
     ;; def=FStar.Sequence.Base.fsti(315,6-316,60); use=FStar.Sequence.Base.fsti(315,6-316,60)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 (Tm_refine_221b0a3a230a2592e694ffc5985b3be4 @u0 @x1 @x2 @x3))
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual (BoxInt 0) @x4))
         (BoxBool_proj_0 (Prims.op_LessThan @x4 (FStar.Sequence.Base.length @u0 @x1 @x3))))
        ;; def=FStar.Sequence.Base.fsti(316,35-316,59); use=FStar.Sequence.Base.fsti(316,35-316,59)
        (= (FStar.Sequence.Base.index @u0 @x1 @x3 @x4) (FStar.Sequence.Base.index @u0 @x1 @x2 @x4)))
       :pattern ((FStar.Sequence.Base.index @u0 @x1 @x3 @x4))
       :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x4))
       :qid l_quant_interp_46932eb17cffacf09b2f8f2f51d92e2e.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Tm_refine_221b0a3a230a2592e694ffc5985b3be4 @u0 @x1 @x2 @x3)
        (Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4 @u0 @x1 @x2 @x3))))
    :qid l_quant_interp_46932eb17cffacf09b2f8f2f51d92e2e))
  :named l_quant_interp_46932eb17cffacf09b2f8f2f51d92e2e))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(426,2-428,50); use=FStar.Sequence.Base.fsti(426,2-428,50)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_4e7dedf32184306271715862156c3c04 @u0)))
     ;; def=FStar.Sequence.Base.fsti(426,2-428,50); use=FStar.Sequence.Base.fsti(426,2-428,50)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         (HasType @x4 @x1)
         (HasType @x5 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThan @x3 @x5))
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x5 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(428,4-428,50); use=FStar.Sequence.Base.fsti(428,4-428,50)
        (=
         (FStar.Sequence.Base.take @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5)
         (FStar.Sequence.Base.update @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x5) @x3 @x4)))
       :pattern
        ((FStar.Sequence.Base.take @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5))
       :qid l_quant_interp_46d23279fec76341a0ec27907e373eea.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_4e7dedf32184306271715862156c3c04 @u0))))
    :qid l_quant_interp_46d23279fec76341a0ec27907e373eea))
  :named l_quant_interp_46d23279fec76341a0ec27907e373eea))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.index_into_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(385,2-387,62); use=FStar.Sequence.Base.fsti(385,2-387,62)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_9ead8e6cde55e30081a5ecd79dade35b @u0)))
     ;; def=FStar.Sequence.Base.fsti(385,2-387,62); use=FStar.Sequence.Base.fsti(385,2-387,62)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         (HasType @x4 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(387,4-387,20); use=FStar.Sequence.Base.fsti(387,4-387,20)
         (<
          (BoxInt_proj_0 @x4)
          (BoxInt_proj_0 (Prims.op_Subtraction (FStar.Sequence.Base.length @u0 @x1 @x2) @x3))))
        ;; def=FStar.Sequence.Base.fsti(387,25-387,62); use=FStar.Sequence.Base.fsti(387,25-387,62)
        (=
         (FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3) @x4)
         (FStar.Sequence.Base.index @u0 @x1 @x2 (Prims.op_Addition @x4 @x3))))
       :pattern ((FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3) @x4))
       :qid l_quant_interp_499455c765986b53ff4685d9ace166bc.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_9ead8e6cde55e30081a5ecd79dade35b @u0))))
    :qid l_quant_interp_499455c765986b53ff4685d9ace166bc))
  :named l_quant_interp_499455c765986b53ff4685d9ace166bc))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(231,2-232,36); use=FStar.Sequence.Base.fsti(231,2-232,36)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_19ec8aaff27090d9e0464fd74e6464d0 @u0)))
     ;; def=FStar.Sequence.Base.fsti(231,2-232,36); use=FStar.Sequence.Base.fsti(231,2-232,36)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u0 @x1 @x2))
         (HasType @x4 @x1))
        ;; def=FStar.Sequence.Base.fsti(232,4-232,36); use=FStar.Sequence.Base.fsti(232,4-232,36)
        (=
         (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4))
         (FStar.Sequence.Base.length @u0 @x1 @x2)))
       :pattern
        ((FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4)))
       :qid l_quant_interp_4a6f60bab779ac348a223f300f1ecae2.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_19ec8aaff27090d9e0464fd74e6464d0 @u0))))
    :qid l_quant_interp_4a6f60bab779ac348a223f300f1ecae2))
  :named l_quant_interp_4a6f60bab779ac348a223f300f1ecae2))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.build_increments_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(181,2-182,37); use=FStar.Sequence.Base.fsti(181,2-182,37)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_4868be7d593c50694a0c86cba212f1e0 @u0)))
     ;; def=FStar.Sequence.Base.fsti(181,2-182,37); use=FStar.Sequence.Base.fsti(181,2-182,37)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 @x1))
        ;; def=FStar.Sequence.Base.fsti(182,4-182,37); use=FStar.Sequence.Base.fsti(182,4-182,37)
        (=
         (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.build @u0 @x1 @x2 @x3))
         (Prims.op_Addition (BoxInt 1) (FStar.Sequence.Base.length @u0 @x1 @x2))))
       :pattern ((FStar.Sequence.Base.build @u0 @x1 @x2 @x3))
       :qid l_quant_interp_4b1b5a0371c653a99e7d6206f29b0087.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_4868be7d593c50694a0c86cba212f1e0 @u0))))
    :qid l_quant_interp_4b1b5a0371c653a99e7d6206f29b0087))
  :named l_quant_interp_4b1b5a0371c653a99e7d6206f29b0087))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(337,2-341,52); use=FStar.Sequence.Base.fsti(337,2-341,52)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_1ada9c02d256ad954b52b91efd105150 @u0)))
     ;; def=FStar.Sequence.Base.fsti(337,2-341,52); use=FStar.Sequence.Base.fsti(337,2-341,52)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1)))
        ;; def=FStar.Sequence.Base.fsti(338,4-341,52); use=FStar.Sequence.Base.fsti(338,4-341,52)
        (iff
         ;; def=FStar.Sequence.Base.fsti(338,4-338,19); use=FStar.Sequence.Base.fsti(338,4-338,19)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(338,4-338,19); use=FStar.Sequence.Base.fsti(338,4-338,19)
          (FStar.Sequence.Base.is_prefix @u0 @x1 @x2 @x3))
         ;; def=FStar.Sequence.Base.fsti(339,6-341,52); use=FStar.Sequence.Base.fsti(339,6-341,52)
         (and
          ;; def=FStar.Sequence.Base.fsti(339,6-339,28); use=FStar.Sequence.Base.fsti(339,6-339,28)
          (<=
           (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))
           (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x3)))
          ;; def=FStar.Sequence.Base.fsti(340,7-341,52); use=FStar.Sequence.Base.fsti(340,7-341,52)
          (forall ((@x4 Term))
           (! (implies
             (and
              (HasType @x4 Prims.nat)
              ;; def=FStar.Sequence.Base.fsti(341,9-341,22); use=FStar.Sequence.Base.fsti(341,9-341,22)
              (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
             ;; def=FStar.Sequence.Base.fsti(341,27-341,51); use=FStar.Sequence.Base.fsti(341,27-341,51)
             (=
              (FStar.Sequence.Base.index @u0 @x1 @x2 @x4)
              (FStar.Sequence.Base.index @u0 @x1 @x3 @x4)))
            :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x4))
            :pattern ((FStar.Sequence.Base.index @u0 @x1 @x3 @x4))
            :qid l_quant_interp_4b895ea37345904e6fe2e4d032429457.2)))))
       :pattern ((FStar.Sequence.Base.is_prefix @u0 @x1 @x2 @x3))
       :qid l_quant_interp_4b895ea37345904e6fe2e4d032429457.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_1ada9c02d256ad954b52b91efd105150 @u0))))
    :qid l_quant_interp_4b895ea37345904e6fe2e4d032429457))
  :named l_quant_interp_4b895ea37345904e6fe2e4d032429457))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.drop_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(372,2-374,54); use=FStar.Sequence.Base.fsti(372,2-374,54)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd @u0)))
     ;; def=FStar.Sequence.Base.fsti(372,2-374,54); use=FStar.Sequence.Base.fsti(372,2-374,54)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(374,4-374,17); use=FStar.Sequence.Base.fsti(374,4-374,17)
         (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(374,22-374,54); use=FStar.Sequence.Base.fsti(374,22-374,54)
        (=
         (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3))
         (Prims.op_Subtraction (FStar.Sequence.Base.length @u0 @x1 @x2) @x3)))
       :pattern ((FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3)))
       :qid l_quant_interp_545da983bfd670142a7c2bb998341191.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd @u0))))
    :qid l_quant_interp_545da983bfd670142a7c2bb998341191))
  :named l_quant_interp_545da983bfd670142a7c2bb998341191))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(340,7-341,52); use=FStar.Sequence.Base.fsti(340,7-341,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Forall U_zero Prims.nat (Tm_abs_35b18bb466d94cee8611661b19248d4a @u0 @x1 @x2 @x3)))
     ;; def=FStar.Sequence.Base.fsti(340,7-341,52); use=FStar.Sequence.Base.fsti(340,7-341,52)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(341,9-341,22); use=FStar.Sequence.Base.fsti(341,9-341,22)
         (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(341,27-341,51); use=FStar.Sequence.Base.fsti(341,27-341,51)
        (= (FStar.Sequence.Base.index @u0 @x1 @x2 @x4) (FStar.Sequence.Base.index @u0 @x1 @x3 @x4)))
       :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x4))
       :pattern ((FStar.Sequence.Base.index @u0 @x1 @x3 @x4))
       :qid l_quant_interp_60d26a0a146fbcb244ce7989c3c270cf.1)))
    :pattern
     ((Valid
       (Prims.l_Forall U_zero Prims.nat (Tm_abs_35b18bb466d94cee8611661b19248d4a @u0 @x1 @x2 @x3))))
    :qid l_quant_interp_60d26a0a146fbcb244ce7989c3c270cf))
  :named l_quant_interp_60d26a0a146fbcb244ce7989c3c270cf))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.append_sums_lengths_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(202,2-203,49); use=FStar.Sequence.Base.fsti(202,2-203,49)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037 @u0)))
     ;; def=FStar.Sequence.Base.fsti(202,2-203,49); use=FStar.Sequence.Base.fsti(202,2-203,49)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1)))
        ;; def=FStar.Sequence.Base.fsti(203,4-203,49); use=FStar.Sequence.Base.fsti(203,4-203,49)
        (=
         (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.append @u0 @x1 @x2 @x3))
         (Prims.op_Addition
          (FStar.Sequence.Base.length @u0 @x1 @x2)
          (FStar.Sequence.Base.length @u0 @x1 @x3))))
       :pattern ((FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.append @u0 @x1 @x2 @x3)))
       :qid l_quant_interp_73140d428fd3eea987088067240bd4bc.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037 @u0))))
    :qid l_quant_interp_73140d428fd3eea987088067240bd4bc))
  :named l_quant_interp_73140d428fd3eea987088067240bd4bc))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.drop_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(537,2-538,27); use=FStar.Sequence.Base.fsti(537,2-538,27)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee @u0)))
     ;; def=FStar.Sequence.Base.fsti(537,2-538,27); use=FStar.Sequence.Base.fsti(537,2-538,27)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(538,4-538,9); use=FStar.Sequence.Base.fsti(538,4-538,9)
         (= @x3 (BoxInt 0)))
        ;; def=FStar.Sequence.Base.fsti(538,14-538,27); use=FStar.Sequence.Base.fsti(538,14-538,27)
        (= (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3) @x2))
       :pattern ((FStar.Sequence.Base.drop @u0 @x1 @x2 @x3))
       :qid l_quant_interp_793840932547c10e2c443c8b663d2743.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee @u0))))
    :qid l_quant_interp_793840932547c10e2c443c8b663d2743))
  :named l_quant_interp_793840932547c10e2c443c8b663d2743))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(255,2-256,91); use=FStar.Sequence.Base.fsti(255,2-256,91)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_f44affb4b17b0be7dc6eba354f798d4c @u0)))
     ;; def=FStar.Sequence.Base.fsti(255,2-256,91); use=FStar.Sequence.Base.fsti(255,2-256,91)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 @x1))
        ;; def=FStar.Sequence.Base.fsti(256,4-256,91); use=FStar.Sequence.Base.fsti(256,4-256,91)
        (iff
         ;; def=FStar.Sequence.Base.fsti(256,4-256,16); use=FStar.Sequence.Base.fsti(256,4-256,16)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(256,4-256,16); use=FStar.Sequence.Base.fsti(256,4-256,16)
          (FStar.Sequence.Base.contains @u0 @x1 @x2 @x3))
         ;; def=FStar.Sequence.Base.fsti(256,22-256,91); use=FStar.Sequence.Base.fsti(256,22-256,91)
         (exists ((@x4 Term))
          (! (and
            (HasType @x4 Prims.nat)
            ;; def=FStar.Sequence.Base.fsti(256,60-256,72); use=FStar.Sequence.Base.fsti(256,60-256,72)
            (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2)))
            ;; def=FStar.Sequence.Base.fsti(256,76-256,90); use=FStar.Sequence.Base.fsti(256,76-256,90)
            (= (FStar.Sequence.Base.index @u0 @x1 @x2 @x4) @x3))
           :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x4))
           :qid l_quant_interp_7f7ab153441ed0181399c7b37631529d.2))))
       :pattern ((FStar.Sequence.Base.contains @u0 @x1 @x2 @x3))
       :qid l_quant_interp_7f7ab153441ed0181399c7b37631529d.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_f44affb4b17b0be7dc6eba354f798d4c @u0))))
    :qid l_quant_interp_7f7ab153441ed0181399c7b37631529d))
  :named l_quant_interp_7f7ab153441ed0181399c7b37631529d))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.rank_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(481,2-481,61); use=FStar.Sequence.Base.fsti(481,2-481,61)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8 @u0)))
     ;; def=FStar.Sequence.Base.fsti(481,2-481,61); use=FStar.Sequence.Base.fsti(481,2-481,61)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
        ;; def=FStar.Sequence.Base.fsti(481,50-481,61); use=FStar.Sequence.Base.fsti(481,50-481,61)
        (= (FStar.Sequence.Base.rank @u0 @x1 @x2) @x2))
       :pattern ((FStar.Sequence.Base.rank @u0 @x1 @x2))
       :qid l_quant_interp_8280de7447bce513d0a07cbca4ab3145.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8 @u0))))
    :qid l_quant_interp_8280de7447bce513d0a07cbca4ab3145))
  :named l_quant_interp_8280de7447bce513d0a07cbca4ab3145))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,2-194,59); use=FStar.Sequence.Base.fsti(191,2-194,59)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58 @u0)))
     ;; def=FStar.Sequence.Base.fsti(191,2-194,59); use=FStar.Sequence.Base.fsti(191,2-194,59)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 @x1)
         (HasType @x4 (Tm_refine_a469932a9415ae1262add82d475afe2e @u0 @x1 @x2 @x3)))
        ;; def=FStar.Sequence.Base.fsti(193,6-194,59); use=FStar.Sequence.Base.fsti(193,6-194,59)
        (and
         ;; def=FStar.Sequence.Base.fsti(193,6-193,49); use=FStar.Sequence.Base.fsti(193,6-193,49)
         (implies
          ;; def=FStar.Sequence.Base.fsti(193,7-193,19); use=FStar.Sequence.Base.fsti(193,7-193,19)
          (= @x4 (FStar.Sequence.Base.length @u0 @x1 @x2))
          ;; def=FStar.Sequence.Base.fsti(193,24-193,48); use=FStar.Sequence.Base.fsti(193,24-193,48)
          (= (FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.build @u0 @x1 @x2 @x3) @x4) @x3))
         ;; def=FStar.Sequence.Base.fsti(194,7-194,59); use=FStar.Sequence.Base.fsti(194,7-194,59)
         (implies
          ;; def=FStar.Sequence.Base.fsti(194,8-194,21); use=FStar.Sequence.Base.fsti(194,8-194,21)
          (not (= @x4 (FStar.Sequence.Base.length @u0 @x1 @x2)))
          ;; def=FStar.Sequence.Base.fsti(194,26-194,58); use=FStar.Sequence.Base.fsti(194,26-194,58)
          (=
           (FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.build @u0 @x1 @x2 @x3) @x4)
           (FStar.Sequence.Base.index @u0 @x1 @x2 @x4)))))
       :pattern
        ((FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.build @u0 @x1 @x2 @x3) @x4))
       :qid l_quant_interp_8f1b6419f7e48aa5b491f842d6bcd5d3.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58 @u0))))
    :qid l_quant_interp_8f1b6419f7e48aa5b491f842d6bcd5d3))
  :named l_quant_interp_8f1b6419f7e48aa5b491f842d6bcd5d3))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(463,2-465,37); use=FStar.Sequence.Base.fsti(463,2-465,37)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_556ab7ab1e52a957c45672d87ed311e8 @u0)))
     ;; def=FStar.Sequence.Base.fsti(463,2-465,37); use=FStar.Sequence.Base.fsti(463,2-465,37)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         (HasType @x4 @x1)
         (HasType @x5 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThan @x3 @x5))
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x5 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(465,4-465,37); use=FStar.Sequence.Base.fsti(465,4-465,37)
        (=
         (FStar.Sequence.Base.drop @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5)
         (FStar.Sequence.Base.drop @u0 @x1 @x2 @x5)))
       :pattern
        ((FStar.Sequence.Base.drop @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5))
       :qid l_quant_interp_99abfabda1815333d13a19ed9195de46.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_556ab7ab1e52a957c45672d87ed311e8 @u0))))
    :qid l_quant_interp_99abfabda1815333d13a19ed9195de46))
  :named l_quant_interp_99abfabda1815333d13a19ed9195de46))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.drop_then_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(556,2-557,61); use=FStar.Sequence.Base.fsti(556,2-557,61)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_9f5c2f6307be795fceb49c4d3977cca5 @u0)))
     ;; def=FStar.Sequence.Base.fsti(556,2-557,61); use=FStar.Sequence.Base.fsti(556,2-557,61)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         (HasType @x4 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(557,4-557,21); use=FStar.Sequence.Base.fsti(557,4-557,21)
         (<=
          (BoxInt_proj_0 (Prims.op_Addition @x3 @x4))
          (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(557,26-557,61); use=FStar.Sequence.Base.fsti(557,26-557,61)
        (=
         (FStar.Sequence.Base.drop @u0 @x1 (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3) @x4)
         (FStar.Sequence.Base.drop @u0 @x1 @x2 (Prims.op_Addition @x3 @x4))))
       :pattern ((FStar.Sequence.Base.drop @u0 @x1 (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3) @x4))
       :qid l_quant_interp_9a62007a81fe7e9f26d5ce87ee4bfeb9.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_9f5c2f6307be795fceb49c4d3977cca5 @u0))))
    :qid l_quant_interp_9a62007a81fe7e9f26d5ce87ee4bfeb9))
  :named l_quant_interp_9a62007a81fe7e9f26d5ce87ee4bfeb9))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(450,2-452,56); use=FStar.Sequence.Base.fsti(450,2-452,56)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a @u0)))
     ;; def=FStar.Sequence.Base.fsti(450,2-452,56); use=FStar.Sequence.Base.fsti(450,2-452,56)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         (HasType @x4 @x1)
         (HasType @x5 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x5 @x3))
         (BoxBool_proj_0 (Prims.op_LessThan @x3 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(452,4-452,56); use=FStar.Sequence.Base.fsti(452,4-452,56)
        (=
         (FStar.Sequence.Base.drop @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5)
         (FStar.Sequence.Base.update
          @u0
          @x1
          (FStar.Sequence.Base.drop @u0 @x1 @x2 @x5)
          (Prims.op_Subtraction @x3 @x5)
          @x4)))
       :pattern
        ((FStar.Sequence.Base.drop @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5))
       :qid l_quant_interp_9c2196baaa89a8fb26a836451697e7a2.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a @u0))))
    :qid l_quant_interp_9c2196baaa89a8fb26a836451697e7a2))
  :named l_quant_interp_9c2196baaa89a8fb26a836451697e7a2))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.build_contains_equiv_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(274,2-275,56); use=FStar.Sequence.Base.fsti(274,2-275,56)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_a29c14cc8769b5fc8264273c81750697 @u0)))
     ;; def=FStar.Sequence.Base.fsti(274,2-275,56); use=FStar.Sequence.Base.fsti(274,2-275,56)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 @x1)
         (HasType @x4 @x1))
        ;; def=FStar.Sequence.Base.fsti(275,4-275,56); use=FStar.Sequence.Base.fsti(275,4-275,56)
        (iff
         ;; def=FStar.Sequence.Base.fsti(275,4-275,26); use=FStar.Sequence.Base.fsti(275,4-275,26)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(275,4-275,26); use=FStar.Sequence.Base.fsti(275,4-275,26)
          (FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.build @u0 @x1 @x2 @x3) @x4))
         ;; def=FStar.Sequence.Base.fsti(275,32-275,56); use=FStar.Sequence.Base.fsti(275,32-275,56)
         (or
          ;; def=FStar.Sequence.Base.fsti(275,33-275,39); use=FStar.Sequence.Base.fsti(275,33-275,39)
          (= @x3 @x4)
          ;; def=FStar.Sequence.Base.fsti(275,43-275,55); use=FStar.Sequence.Base.fsti(275,43-275,55)
          (Valid
           ;; def=FStar.Sequence.Base.fsti(275,43-275,55); use=FStar.Sequence.Base.fsti(275,43-275,55)
           (FStar.Sequence.Base.contains @u0 @x1 @x2 @x4)))))
       :pattern
        ((FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.build @u0 @x1 @x2 @x3) @x4))
       :qid l_quant_interp_9de7af1e2f88a07ba9fce3a8574c2055.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_a29c14cc8769b5fc8264273c81750697 @u0))))
    :qid l_quant_interp_9de7af1e2f88a07ba9fce3a8574c2055))
  :named l_quant_interp_9de7af1e2f88a07ba9fce3a8574c2055))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(301,4-301,83); use=FStar.Sequence.Base.fsti(301,4-301,83)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Exists U_zero Prims.nat (Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653 @x0 @u1 @x2 @x3 @x4)))
     ;; def=FStar.Sequence.Base.fsti(301,4-301,83); use=FStar.Sequence.Base.fsti(301,4-301,83)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 Prims.nat)
        (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x0 @x5))
        (BoxBool_proj_0 (Prims.op_LessThan @x5 (FStar.Sequence.Base.length @u1 @x2 @x3)))
        ;; def=FStar.Sequence.Base.fsti(301,68-301,82); use=FStar.Sequence.Base.fsti(301,68-301,82)
        (= (FStar.Sequence.Base.index @u1 @x2 @x3 @x5) @x4))
       :pattern ((FStar.Sequence.Base.index @u1 @x2 @x3 @x5))
       :qid l_quant_interp_af991c20961bf462dac8ad7f38367bce.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        U_zero
        Prims.nat
        (Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653 @x0 @u1 @x2 @x3 @x4))))
    :qid l_quant_interp_af991c20961bf462dac8ad7f38367bce))
  :named l_quant_interp_af991c20961bf462dac8ad7f38367bce))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.length_zero_implies_empty_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(165,2-165,83); use=FStar.Sequence.Base.fsti(165,2-165,83)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_64aa22b2c983112b763b0cb478d22dd3 @u0)))
     ;; def=FStar.Sequence.Base.fsti(165,2-165,83); use=FStar.Sequence.Base.fsti(165,2-165,83)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         ;; def=FStar.Sequence.Base.fsti(165,56-165,68); use=FStar.Sequence.Base.fsti(165,56-165,68)
         (= (FStar.Sequence.Base.length @u0 @x1 @x2) (BoxInt 0)))
        ;; def=FStar.Sequence.Base.fsti(165,73-165,83); use=FStar.Sequence.Base.fsti(165,73-165,83)
        (= @x2 (FStar.Sequence.Base.empty @u0 @x1)))
       :pattern ((FStar.Sequence.Base.length @u0 @x1 @x2))
       :qid l_quant_interp_b033466972936157e6398ad19214dae2.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_64aa22b2c983112b763b0cb478d22dd3 @u0))))
    :qid l_quant_interp_b033466972936157e6398ad19214dae2))
  :named l_quant_interp_b033466972936157e6398ad19214dae2))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.append_take_drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(528,2-529,80); use=FStar.Sequence.Base.fsti(528,2-529,80)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_65b424fe635f03728a0a355c8501d87e @u0)))
     ;; def=FStar.Sequence.Base.fsti(528,2-529,80); use=FStar.Sequence.Base.fsti(528,2-529,80)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         (HasType @x4 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThan @x3 @x4))
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x4 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(529,31-529,80); use=FStar.Sequence.Base.fsti(529,31-529,80)
        (Valid
         ;; def=FStar.Sequence.Base.fsti(529,31-529,80); use=FStar.Sequence.Base.fsti(529,31-529,80)
         (Prims.precedes
          U_zero
          U_zero
          Prims.nat
          Prims.nat
          (FStar.Sequence.Base.length
           @u0
           @x1
           (FStar.Sequence.Base.append
            @u0
            @x1
            (FStar.Sequence.Base.take @u0 @x1 @x2 @x3)
            (FStar.Sequence.Base.drop @u0 @x1 @x2 @x4)))
          (FStar.Sequence.Base.length @u0 @x1 @x2))))
       :pattern
        ((FStar.Sequence.Base.length
          @u0
          @x1
          (FStar.Sequence.Base.append
           @u0
           @x1
           (FStar.Sequence.Base.take @u0 @x1 @x2 @x3)
           (FStar.Sequence.Base.drop @u0 @x1 @x2 @x4))))
       :qid l_quant_interp_b300cb570584be0e80c866921b22df44.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_65b424fe635f03728a0a355c8501d87e @u0))))
    :qid l_quant_interp_b300cb570584be0e80c866921b22df44))
  :named l_quant_interp_b300cb570584be0e80c866921b22df44))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(475,2-476,62); use=FStar.Sequence.Base.fsti(475,2-476,62)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_70280b6c57e696921cb5cfdce2479e09 @u0)))
     ;; def=FStar.Sequence.Base.fsti(475,2-476,62); use=FStar.Sequence.Base.fsti(475,2-476,62)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 @x1)
         (HasType @x4 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(476,4-476,17); use=FStar.Sequence.Base.fsti(476,4-476,17)
         (<= (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(476,22-476,62); use=FStar.Sequence.Base.fsti(476,22-476,62)
        (=
         (FStar.Sequence.Base.drop @u0 @x1 (FStar.Sequence.Base.build @u0 @x1 @x2 @x3) @x4)
         (FStar.Sequence.Base.build @u0 @x1 (FStar.Sequence.Base.drop @u0 @x1 @x2 @x4) @x3)))
       :pattern ((FStar.Sequence.Base.drop @u0 @x1 (FStar.Sequence.Base.build @u0 @x1 @x2 @x3) @x4))
       :qid l_quant_interp_b345e8eb78679a6f37bc62c8c8bcd674.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_70280b6c57e696921cb5cfdce2479e09 @u0))))
    :qid l_quant_interp_b345e8eb78679a6f37bc62c8c8bcd674))
  :named l_quant_interp_b345e8eb78679a6f37bc62c8c8bcd674))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.append_then_take_or_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(413,2-415,73); use=FStar.Sequence.Base.fsti(413,2-415,73)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_fa388bd14d1f37066c80a0239ba94b12 @u0)))
     ;; def=FStar.Sequence.Base.fsti(413,2-415,73); use=FStar.Sequence.Base.fsti(413,2-415,73)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x4 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(415,4-415,16); use=FStar.Sequence.Base.fsti(415,4-415,16)
         (= @x4 (FStar.Sequence.Base.length @u0 @x1 @x2)))
        ;; def=FStar.Sequence.Base.fsti(415,21-415,73); use=FStar.Sequence.Base.fsti(415,21-415,73)
        (and
         ;; def=FStar.Sequence.Base.fsti(415,21-415,45); use=FStar.Sequence.Base.fsti(415,21-415,45)
         (= (FStar.Sequence.Base.take @u0 @x1 (FStar.Sequence.Base.append @u0 @x1 @x2 @x3) @x4) @x2)
         ;; def=FStar.Sequence.Base.fsti(415,49-415,73); use=FStar.Sequence.Base.fsti(415,49-415,73)
         (= (FStar.Sequence.Base.drop @u0 @x1 (FStar.Sequence.Base.append @u0 @x1 @x2 @x3) @x4) @x3)))
       :pattern
        ((FStar.Sequence.Base.take @u0 @x1 (FStar.Sequence.Base.append @u0 @x1 @x2 @x3) @x4))
       :pattern
        ((FStar.Sequence.Base.drop @u0 @x1 (FStar.Sequence.Base.append @u0 @x1 @x2 @x3) @x4))
       :qid l_quant_interp_ba62e326ef893be3d08e153ae3d48345.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_fa388bd14d1f37066c80a0239ba94b12 @u0))))
    :qid l_quant_interp_ba62e326ef893be3d08e153ae3d48345))
  :named l_quant_interp_ba62e326ef893be3d08e153ae3d48345))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.length_of_empty_is_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(157,2-157,67); use=FStar.Sequence.Base.fsti(157,2-157,67)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_3f61847578758d35759ddb879673a3ba @u0)))
     ;; def=FStar.Sequence.Base.fsti(157,2-157,67); use=FStar.Sequence.Base.fsti(157,2-157,67)
     (forall ((@x1 Term))
      (! (implies
        (HasType @x1 (Tm_type @u0))
        ;; def=FStar.Sequence.Base.fsti(157,45-157,67); use=FStar.Sequence.Base.fsti(157,45-157,67)
        (= (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.empty @u0 @x1)) (BoxInt 0)))
       :pattern ((FStar.Sequence.Base.empty @u0 @x1))
       :qid l_quant_interp_c4effbbadfcf1ba5ac8d12a1387e7a11.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_3f61847578758d35759ddb879673a3ba @u0))))
    :qid l_quant_interp_c4effbbadfcf1ba5ac8d12a1387e7a11))
  :named l_quant_interp_c4effbbadfcf1ba5ac8d12a1387e7a11))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.take_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(349,2-350,43); use=FStar.Sequence.Base.fsti(349,2-350,43)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_5f54611748f16fa67cb919aa85e273bb @u0)))
     ;; def=FStar.Sequence.Base.fsti(349,2-350,43); use=FStar.Sequence.Base.fsti(349,2-350,43)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(350,4-350,17); use=FStar.Sequence.Base.fsti(350,4-350,17)
         (<= (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(350,22-350,43); use=FStar.Sequence.Base.fsti(350,22-350,43)
        (= (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3)) @x3))
       :pattern ((FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3)))
       :qid l_quant_interp_c67a4f74a1932bd50e719e569b5f30c3.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_5f54611748f16fa67cb919aa85e273bb @u0))))
    :qid l_quant_interp_c67a4f74a1932bd50e719e569b5f30c3))
  :named l_quant_interp_c67a4f74a1932bd50e719e569b5f30c3))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.empty_doesnt_contain_anything_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(265,2-265,79); use=FStar.Sequence.Base.fsti(265,2-265,79)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_86473cec78b2ecfc16387058cf9f8d0e @u0)))
     ;; def=FStar.Sequence.Base.fsti(265,2-265,79); use=FStar.Sequence.Base.fsti(265,2-265,79)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
        ;; def=FStar.Sequence.Base.fsti(265,60-265,79); use=FStar.Sequence.Base.fsti(265,60-265,79)
        (not
         ;; def=FStar.Sequence.Base.fsti(265,61-265,79); use=FStar.Sequence.Base.fsti(265,61-265,79)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(265,61-265,79); use=FStar.Sequence.Base.fsti(265,61-265,79)
          (FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.empty @u0 @x1) @x2))))
       :pattern ((FStar.Sequence.Base.contains @u0 @x1 (FStar.Sequence.Base.empty @u0 @x1) @x2))
       :qid l_quant_interp_c8eb1d33012ae91933132ed5e328d61c.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_86473cec78b2ecfc16387058cf9f8d0e @u0))))
    :qid l_quant_interp_c8eb1d33012ae91933132ed5e328d61c))
  :named l_quant_interp_c8eb1d33012ae91933132ed5e328d61c))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.element_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(490,2-491,47); use=FStar.Sequence.Base.fsti(490,2-491,47)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_c1e53a2c41a859287b57cbda24e18e37 @u0)))
     ;; def=FStar.Sequence.Base.fsti(490,2-491,47); use=FStar.Sequence.Base.fsti(490,2-491,47)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(491,4-491,16); use=FStar.Sequence.Base.fsti(491,4-491,16)
         (< (BoxInt_proj_0 @x3) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(491,21-491,47); use=FStar.Sequence.Base.fsti(491,21-491,47)
        (Valid
         ;; def=FStar.Sequence.Base.fsti(491,21-491,47); use=FStar.Sequence.Base.fsti(491,21-491,47)
         (Prims.precedes
          @u0
          @u0
          @x1
          (FStar.Sequence.Base.seq @u0 @x1)
          (FStar.Sequence.Base.rank @u0 @x1 (FStar.Sequence.Base.index @u0 @x1 @x2 @x3))
          (FStar.Sequence.Base.rank @u0 (FStar.Sequence.Base.seq @u0 @x1) @x2))))
       :pattern ((FStar.Sequence.Base.rank @u0 @x1 (FStar.Sequence.Base.index @u0 @x1 @x2 @x3)))
       :qid l_quant_interp_cc537614db0fc3f63e5d8f4fc8f490ba.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_c1e53a2c41a859287b57cbda24e18e37 @u0))))
    :qid l_quant_interp_cc537614db0fc3f63e5d8f4fc8f490ba))
  :named l_quant_interp_cc537614db0fc3f63e5d8f4fc8f490ba))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(288,4-288,82); use=FStar.Sequence.Base.fsti(288,4-288,82)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Exists U_zero Prims.nat (Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a @x0 @u1 @x2 @x3 @x4)))
     ;; def=FStar.Sequence.Base.fsti(288,4-288,82); use=FStar.Sequence.Base.fsti(288,4-288,82)
     (exists ((@x5 Term))
      (! (and
        (HasType @x5 Prims.nat)
        ;; def=FStar.Sequence.Base.fsti(288,42-288,47); use=FStar.Sequence.Base.fsti(288,42-288,47)
        (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 @x0))
        ;; def=FStar.Sequence.Base.fsti(288,51-288,63); use=FStar.Sequence.Base.fsti(288,51-288,63)
        (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Sequence.Base.length @u1 @x2 @x3)))
        ;; def=FStar.Sequence.Base.fsti(288,67-288,81); use=FStar.Sequence.Base.fsti(288,67-288,81)
        (= (FStar.Sequence.Base.index @u1 @x2 @x3 @x5) @x4))
       :pattern ((FStar.Sequence.Base.index @u1 @x2 @x3 @x5))
       :qid l_quant_interp_d709f5c4135e5a34e8c3b31617f99566.1)))
    :pattern
     ((Valid
       (Prims.l_Exists
        U_zero
        Prims.nat
        (Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a @x0 @u1 @x2 @x3 @x4))))
    :qid l_quant_interp_d709f5c4135e5a34e8c3b31617f99566))
  :named l_quant_interp_d709f5c4135e5a34e8c3b31617f99566))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(437,2-439,37); use=FStar.Sequence.Base.fsti(437,2-439,37)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_d0f10085d08445dbfe5ffedb31b98f42 @u0)))
     ;; def=FStar.Sequence.Base.fsti(437,2-439,37); use=FStar.Sequence.Base.fsti(437,2-439,37)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         (HasType @x4 @x1)
         (HasType @x5 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x5 @x3))
         (BoxBool_proj_0 (Prims.op_LessThan @x3 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(439,4-439,37); use=FStar.Sequence.Base.fsti(439,4-439,37)
        (=
         (FStar.Sequence.Base.take @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5)
         (FStar.Sequence.Base.take @u0 @x1 @x2 @x5)))
       :pattern
        ((FStar.Sequence.Base.take @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5))
       :qid l_quant_interp_dfdb2efc8a7d576bfc28878a09a21e3a.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_d0f10085d08445dbfe5ffedb31b98f42 @u0))))
    :qid l_quant_interp_dfdb2efc8a7d576bfc28878a09a21e3a))
  :named l_quant_interp_dfdb2efc8a7d576bfc28878a09a21e3a))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.singleton_length_one_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(172,2-172,88); use=FStar.Sequence.Base.fsti(172,2-172,88)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_89bea7ef285f273994c80cbba3bda413 @u0)))
     ;; def=FStar.Sequence.Base.fsti(172,2-172,88); use=FStar.Sequence.Base.fsti(172,2-172,88)
     (forall ((@x1 Term) (@x2 Term))
      (! (implies
        (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
        ;; def=FStar.Sequence.Base.fsti(172,64-172,88); use=FStar.Sequence.Base.fsti(172,64-172,88)
        (=
         (FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.singleton @u0 @x1 @x2))
         (BoxInt 1)))
       :pattern ((FStar.Sequence.Base.length @u0 @x1 (FStar.Sequence.Base.singleton @u0 @x1 @x2)))
       :qid l_quant_interp_e23fff6c7dca91a848b8efa17c432ebf.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_89bea7ef285f273994c80cbba3bda413 @u0))))
    :qid l_quant_interp_e23fff6c7dca91a848b8efa17c432ebf))
  :named l_quant_interp_e23fff6c7dca91a848b8efa17c432ebf))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.take_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(546,2-547,31); use=FStar.Sequence.Base.fsti(546,2-547,31)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c @u0)))
     ;; def=FStar.Sequence.Base.fsti(546,2-547,31); use=FStar.Sequence.Base.fsti(546,2-547,31)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         ;; def=FStar.Sequence.Base.fsti(547,4-547,9); use=FStar.Sequence.Base.fsti(547,4-547,9)
         (= @x3 (BoxInt 0)))
        ;; def=FStar.Sequence.Base.fsti(547,14-547,31); use=FStar.Sequence.Base.fsti(547,14-547,31)
        (= (FStar.Sequence.Base.take @u0 @x1 @x2 @x3) (FStar.Sequence.Base.empty @u0 @x1)))
       :pattern ((FStar.Sequence.Base.take @u0 @x1 @x2 @x3))
       :qid l_quant_interp_ed23b4135404f708d8fac5d51e0ec9a7.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c @u0))))
    :qid l_quant_interp_ed23b4135404f708d8fac5d51e0ec9a7))
  :named l_quant_interp_ed23b4135404f708d8fac5d51e0ec9a7))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.extensionality_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(324,2-325,24); use=FStar.Sequence.Base.fsti(324,2-325,24)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_d92f5ae918ff8257c4ef99a370103dd6 @u0)))
     ;; def=FStar.Sequence.Base.fsti(324,2-325,24); use=FStar.Sequence.Base.fsti(324,2-325,24)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1))
         ;; def=FStar.Sequence.Base.fsti(325,4-325,13); use=FStar.Sequence.Base.fsti(325,4-325,13)
         (Valid
          ;; def=FStar.Sequence.Base.fsti(325,4-325,13); use=FStar.Sequence.Base.fsti(325,4-325,13)
          (FStar.Sequence.Base.equal @u0 @x1 @x2 @x3)))
        ;; def=FStar.Sequence.Base.fsti(325,18-325,24); use=FStar.Sequence.Base.fsti(325,18-325,24)
        (= @x2 @x3))
       :pattern ((FStar.Sequence.Base.equal @u0 @x1 @x2 @x3))
       :qid l_quant_interp_f925dc37534637ce5439b9a1b483261b.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_d92f5ae918ff8257c4ef99a370103dd6 @u0))))
    :qid l_quant_interp_f925dc37534637ce5439b9a1b483261b))
  :named l_quant_interp_f925dc37534637ce5439b9a1b483261b))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,2-246,59); use=FStar.Sequence.Base.fsti(242,2-246,59)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_226980d47f02bb277fa3a3454c1e0d86 @u0)))
     ;; def=FStar.Sequence.Base.fsti(242,2-246,59); use=FStar.Sequence.Base.fsti(242,2-246,59)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u0 @x1 @x2))
         (HasType @x4 @x1)
         (HasType @x5 (Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae @u0 @x1 @x2 @x3 @x4))
         ;; def=FStar.Sequence.Base.fsti(244,6-244,18); use=FStar.Sequence.Base.fsti(244,6-244,18)
         (< (BoxInt_proj_0 @x5) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(245,10-246,59); use=FStar.Sequence.Base.fsti(245,10-246,59)
        (and
         ;; def=FStar.Sequence.Base.fsti(245,10-245,49); use=FStar.Sequence.Base.fsti(245,10-245,49)
         (implies
          ;; def=FStar.Sequence.Base.fsti(245,11-245,16); use=FStar.Sequence.Base.fsti(245,11-245,16)
          (= @x3 @x5)
          ;; def=FStar.Sequence.Base.fsti(245,21-245,48); use=FStar.Sequence.Base.fsti(245,21-245,48)
          (=
           (FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5)
           @x4))
         ;; def=FStar.Sequence.Base.fsti(246,11-246,59); use=FStar.Sequence.Base.fsti(246,11-246,59)
         (implies
          ;; def=FStar.Sequence.Base.fsti(246,12-246,18); use=FStar.Sequence.Base.fsti(246,12-246,18)
          (not (= @x3 @x5))
          ;; def=FStar.Sequence.Base.fsti(246,23-246,58); use=FStar.Sequence.Base.fsti(246,23-246,58)
          (=
           (FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5)
           (FStar.Sequence.Base.index @u0 @x1 @x2 @x5)))))
       :pattern
        ((FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) @x5))
       :qid l_quant_interp_fa8733244febeca3a5ca4a3bcca47d48.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_226980d47f02bb277fa3a3454c1e0d86 @u0))))
    :qid l_quant_interp_fa8733244febeca3a5ca4a3bcca47d48))
  :named l_quant_interp_fa8733244febeca3a5ca4a3bcca47d48))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,2-223,78); use=FStar.Sequence.Base.fsti(220,2-223,78)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_8d358181fb543677b26f55a7904e4031 @u0)))
     ;; def=FStar.Sequence.Base.fsti(220,2-223,78); use=FStar.Sequence.Base.fsti(220,2-223,78)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x4 (Tm_refine_ab942e165deda51058c658372e5bc9fd @u0 @x1 @x2 @x3)))
        ;; def=FStar.Sequence.Base.fsti(222,6-223,78); use=FStar.Sequence.Base.fsti(222,6-223,78)
        (and
         ;; def=FStar.Sequence.Base.fsti(222,6-222,62); use=FStar.Sequence.Base.fsti(222,6-222,62)
         (implies
          ;; def=FStar.Sequence.Base.fsti(222,7-222,20); use=FStar.Sequence.Base.fsti(222,7-222,20)
          (< (BoxInt_proj_0 @x4) (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2)))
          ;; def=FStar.Sequence.Base.fsti(222,25-222,61); use=FStar.Sequence.Base.fsti(222,25-222,61)
          (=
           (FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.append @u0 @x1 @x2 @x3) @x4)
           (FStar.Sequence.Base.index @u0 @x1 @x2 @x4)))
         ;; def=FStar.Sequence.Base.fsti(223,7-223,78); use=FStar.Sequence.Base.fsti(223,7-223,78)
         (implies
          ;; def=FStar.Sequence.Base.fsti(223,8-223,22); use=FStar.Sequence.Base.fsti(223,8-223,22)
          (<= (BoxInt_proj_0 (FStar.Sequence.Base.length @u0 @x1 @x2)) (BoxInt_proj_0 @x4))
          ;; def=FStar.Sequence.Base.fsti(223,27-223,77); use=FStar.Sequence.Base.fsti(223,27-223,77)
          (=
           (FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.append @u0 @x1 @x2 @x3) @x4)
           (FStar.Sequence.Base.index
            @u0
            @x1
            @x3
            (Prims.op_Subtraction @x4 (FStar.Sequence.Base.length @u0 @x1 @x2)))))))
       :pattern
        ((FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.append @u0 @x1 @x2 @x3) @x4))
       :qid l_quant_interp_fa9e9422e3d40e87423b0b97e1310fc0.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_8d358181fb543677b26f55a7904e4031 @u0))))
    :qid l_quant_interp_fa9e9422e3d40e87423b0b97e1310fc0))
  :named l_quant_interp_fa9e9422e3d40e87423b0b97e1310fc0))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.Sequence.Base.index_into_take_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(362,2-364,62); use=FStar.Sequence.Base.fsti(362,2-364,62)
  (forall ((@u0 Universe))
   (! (iff
     (Valid
      (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_302d626478169f0b02fc58261f2406b3 @u0)))
     ;; def=FStar.Sequence.Base.fsti(362,2-364,62); use=FStar.Sequence.Base.fsti(362,2-364,62)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
      (! (implies
        (and
         (HasType @x1 (Tm_type @u0))
         (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
         (HasType @x3 Prims.nat)
         (HasType @x4 Prims.nat)
         (BoxBool_proj_0 (Prims.op_LessThan @x4 @x3))
         (BoxBool_proj_0 (Prims.op_LessThanOrEqual @x3 (FStar.Sequence.Base.length @u0 @x1 @x2))))
        ;; def=FStar.Sequence.Base.fsti(364,31-364,62); use=FStar.Sequence.Base.fsti(364,31-364,62)
        (=
         (FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3) @x4)
         (FStar.Sequence.Base.index @u0 @x1 @x2 @x4)))
       :pattern ((FStar.Sequence.Base.index @u0 @x1 (FStar.Sequence.Base.take @u0 @x1 @x2 @x3) @x4))
       :pattern
        ((FStar.Sequence.Base.index @u0 @x1 @x2 @x4) (FStar.Sequence.Base.take @u0 @x1 @x2 @x3))
       :qid l_quant_interp_fcb7f6089c8b008baa542450bbcdaf7a.1)))
    :pattern
     ((Valid
       (Prims.l_Forall (U_succ @u0) (Tm_type @u0) (Tm_abs_302d626478169f0b02fc58261f2406b3 @u0))))
    :qid l_quant_interp_fcb7f6089c8b008baa542450bbcdaf7a))
  :named l_quant_interp_fcb7f6089c8b008baa542450bbcdaf7a))
; Lemma: FStar.Sequence.Ambient.all_seq_facts_ambient
;;; Fact-ids: Name FStar.Sequence.Ambient.all_seq_facts_ambient; Namespace FStar.Sequence.Ambient
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     ;; def=FStar.Sequence.Ambient.fst(44,11-44,28); use=FStar.Sequence.Ambient.fst(44,11-44,28)
     (Valid
      ;; def=FStar.Sequence.Ambient.fst(44,11-44,28); use=FStar.Sequence.Ambient.fst(44,11-44,28)
      (FStar.Sequence.Base.all_seq_facts @u0)))
    :pattern ((FStar.Sequence.Base.seq @u0 @x1))
    :qid lemma_FStar.Sequence.Ambient.all_seq_facts_ambient))
  :named lemma_FStar.Sequence.Ambient.all_seq_facts_ambient))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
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
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
;;; Fact-ids: Name Prims.op_disEquality; Namespace Prims
(assert
 (! ;; def=Prims.fst(562,4-562,18); use=Prims.fst(562,4-562,18)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_disEquality @x0 @x1 @x2) (BoxBool (not (= @x1 @x2))))
    :pattern ((Prims.op_disEquality @x0 @x1 @x2))
    :qid primitive_Prims.op_disEquality))
  :named primitive_Prims.op_disEquality))
; refinement_interpretation
;;; Fact-ids: Name FStar.Sequence.Base.take; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(109,36-109,69); use=FStar.Sequence.Base.fsti(109,36-109,69)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Sequence.Base.fsti(109,49-109,68); use=FStar.Sequence.Base.fsti(109,49-109,68)
      (<= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Sequence.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_05f23a34de0c19792bb8d663201af6cc))
  :named refinement_interpretation_Tm_refine_05f23a34de0c19792bb8d663201af6cc))
; refinement_interpretation
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Base.fsti(316,35-316,54)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_221b0a3a230a2592e694ffc5985b3be4 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
      (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Base.fsti(316,49-316,54)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Sequence.Base.length @u2 @x3 @x4)))
      ;; def=Prims.fst(642,18-642,24); use=Prims.fst(642,18-642,24)
      (>= (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Base.fsti(316,35-316,40)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Sequence.Base.length @u2 @x3 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_221b0a3a230a2592e694ffc5985b3be4 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_221b0a3a230a2592e694ffc5985b3be4))
  :named refinement_interpretation_Tm_refine_221b0a3a230a2592e694ffc5985b3be4))
; refinement_interpretation
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,67-242,102); use=FStar.Sequence.Base.fsti(242,67-242,102)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Sequence.Base.fsti(242,75-242,100); use=FStar.Sequence.Base.fsti(242,75-242,100)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Sequence.Base.length @u2 @x3 (FStar.Sequence.Base.update @u2 @x3 @x4 @x5 @x6))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae))
  :named refinement_interpretation_Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae))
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
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,37-242,100); use=FStar.Sequence.Base.fsti(242,37-242,100)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_338a0a8d84a4ff0eaabaf3609619fd6a @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Sequence.Base.fsti(242,44-242,100); use=FStar.Sequence.Base.fsti(242,44-242,100)
      (or
       ;; def=FStar.Sequence.Base.fsti(242,44-242,56); use=FStar.Sequence.Base.fsti(245,11-245,12)
       (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Sequence.Base.length @u2 @x3 @x4)))
       ;; def=FStar.Sequence.Base.fsti(242,75-242,100); use=FStar.Sequence.Base.fsti(245,15-245,16)
       (<
        (BoxInt_proj_0 @x1)
        (BoxInt_proj_0
         (FStar.Sequence.Base.length @u2 @x3 (FStar.Sequence.Base.update @u2 @x3 @x4 @x5 @x6)))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_338a0a8d84a4ff0eaabaf3609619fd6a @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_338a0a8d84a4ff0eaabaf3609619fd6a))
  :named refinement_interpretation_Tm_refine_338a0a8d84a4ff0eaabaf3609619fd6a))
; refinement_interpretation
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(425,14-425,72); use=FStar.Sequence.Base.fsti(425,14-425,72)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_44803f3b37dc634b6eec2723c239d737 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Sequence.Base.fsti(425,15-425,47); use=FStar.Sequence.Base.fsti(425,15-425,47)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(425,15-425,47); use=FStar.Sequence.Base.fsti(425,15-425,47)
       (FStar.Sequence.Base.update_maintains_length_fact @u2))
      ;; def=FStar.Sequence.Base.fsti(425,51-425,71); use=FStar.Sequence.Base.fsti(425,51-425,71)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(425,51-425,71); use=FStar.Sequence.Base.fsti(425,51-425,71)
       (FStar.Sequence.Base.take_length_fact @u2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_44803f3b37dc634b6eec2723c239d737 @u2)))
    :qid refinement_interpretation_Tm_refine_44803f3b37dc634b6eec2723c239d737))
  :named refinement_interpretation_Tm_refine_44803f3b37dc634b6eec2723c239d737))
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
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,44-242,100); use=FStar.Sequence.Base.fsti(242,44-242,100)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7ff6b523b1cbb229223bd81cf1303a87 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Sequence.Base.fsti(242,44-242,100); use=FStar.Sequence.Base.fsti(242,44-242,100)
      (or
       ;; def=FStar.Sequence.Base.fsti(242,75-242,100); use=FStar.Sequence.Base.fsti(246,17-246,18)
       (<
        (BoxInt_proj_0 @x1)
        (BoxInt_proj_0
         (FStar.Sequence.Base.length @u2 @x3 (FStar.Sequence.Base.update @u2 @x3 @x4 @x5 @x6))))
       ;; def=FStar.Sequence.Base.fsti(242,44-242,56); use=FStar.Sequence.Base.fsti(246,12-246,13)
       (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Sequence.Base.length @u2 @x3 @x4))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7ff6b523b1cbb229223bd81cf1303a87 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_7ff6b523b1cbb229223bd81cf1303a87))
  :named refinement_interpretation_Tm_refine_7ff6b523b1cbb229223bd81cf1303a87))
; refinement_interpretation
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(449,14-449,72); use=FStar.Sequence.Base.fsti(449,14-449,72)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_98660dd1aa886eb2cb14918c16c48dc7 @u2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=FStar.Sequence.Base.fsti(449,15-449,47); use=FStar.Sequence.Base.fsti(449,15-449,47)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(449,15-449,47); use=FStar.Sequence.Base.fsti(449,15-449,47)
       (FStar.Sequence.Base.update_maintains_length_fact @u2))
      ;; def=FStar.Sequence.Base.fsti(449,51-449,71); use=FStar.Sequence.Base.fsti(449,51-449,71)
      (Valid
       ;; def=FStar.Sequence.Base.fsti(449,51-449,71); use=FStar.Sequence.Base.fsti(449,51-449,71)
       (FStar.Sequence.Base.drop_length_fact @u2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_98660dd1aa886eb2cb14918c16c48dc7 @u2)))
    :qid refinement_interpretation_Tm_refine_98660dd1aa886eb2cb14918c16c48dc7))
  :named refinement_interpretation_Tm_refine_98660dd1aa886eb2cb14918c16c48dc7))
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
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,44-191,76); use=FStar.Sequence.Base.fsti(191,44-191,76)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a469932a9415ae1262add82d475afe2e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Sequence.Base.fsti(191,52-191,74); use=FStar.Sequence.Base.fsti(191,52-191,74)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Sequence.Base.length @u2 @x3 (FStar.Sequence.Base.build @u2 @x3 @x4 @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a469932a9415ae1262add82d475afe2e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_a469932a9415ae1262add82d475afe2e))
  :named refinement_interpretation_Tm_refine_a469932a9415ae1262add82d475afe2e))
; refinement_interpretation
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,50-220,85); use=FStar.Sequence.Base.fsti(220,50-220,85)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ab942e165deda51058c658372e5bc9fd @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Sequence.Base.fsti(220,58-220,83); use=FStar.Sequence.Base.fsti(220,58-220,83)
      (<
       (BoxInt_proj_0 @x1)
       (BoxInt_proj_0
        (FStar.Sequence.Base.length @u2 @x3 (FStar.Sequence.Base.append @u2 @x3 @x4 @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ab942e165deda51058c658372e5bc9fd @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_ab942e165deda51058c658372e5bc9fd))
  :named refinement_interpretation_Tm_refine_ab942e165deda51058c658372e5bc9fd))
; refinement_interpretation
;;; Fact-ids: Name FStar.Sequence.Permutation.nat_at_most; Namespace FStar.Sequence.Permutation
(assert
 (! ;; def=FStar.Sequence.Permutation.fsti(37,26-37,41); use=FStar.Sequence.Permutation.fsti(37,26-37,41)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Sequence.Permutation.fsti(37,34-37,39); use=FStar.Sequence.Permutation.fsti(37,34-37,39)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x2)))
    :qid refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_interpretation_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; refinement_interpretation
;;; Fact-ids: Name FStar.Sequence.Base.index; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,37-72,57); use=FStar.Sequence.Base.fsti(72,37-72,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Base.fsti(72,44-72,56)
      (< (BoxInt_proj_0 @x1) (BoxInt_proj_0 (FStar.Sequence.Base.length @u2 @x3 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_cbf770e524ca53b6017e68641a1ba216))
  :named refinement_interpretation_Tm_refine_cbf770e524ca53b6017e68641a1ba216))
; refinement kinding
;;; Fact-ids: Name FStar.Sequence.Base.take; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(109,36-109,69); use=FStar.Sequence.Base.fsti(109,36-109,69)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_05f23a34de0c19792bb8d663201af6cc))
  :named refinement_kinding_Tm_refine_05f23a34de0c19792bb8d663201af6cc))
; refinement kinding
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Base.fsti(316,35-316,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_221b0a3a230a2592e694ffc5985b3be4 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_221b0a3a230a2592e694ffc5985b3be4 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_221b0a3a230a2592e694ffc5985b3be4))
  :named refinement_kinding_Tm_refine_221b0a3a230a2592e694ffc5985b3be4))
; refinement kinding
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,67-242,102); use=FStar.Sequence.Base.fsti(242,67-242,102)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae))
  :named refinement_kinding_Tm_refine_2c6b39c5e6a65eccfbdd4d997e77d0ae))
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
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,37-242,100); use=FStar.Sequence.Base.fsti(242,37-242,100)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_338a0a8d84a4ff0eaabaf3609619fd6a @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_338a0a8d84a4ff0eaabaf3609619fd6a @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_338a0a8d84a4ff0eaabaf3609619fd6a))
  :named refinement_kinding_Tm_refine_338a0a8d84a4ff0eaabaf3609619fd6a))
; refinement kinding
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(425,14-425,72); use=FStar.Sequence.Base.fsti(425,14-425,72)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_44803f3b37dc634b6eec2723c239d737 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_44803f3b37dc634b6eec2723c239d737 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_44803f3b37dc634b6eec2723c239d737))
  :named refinement_kinding_Tm_refine_44803f3b37dc634b6eec2723c239d737))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,44-242,100); use=FStar.Sequence.Base.fsti(242,44-242,100)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_7ff6b523b1cbb229223bd81cf1303a87 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_7ff6b523b1cbb229223bd81cf1303a87 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7ff6b523b1cbb229223bd81cf1303a87))
  :named refinement_kinding_Tm_refine_7ff6b523b1cbb229223bd81cf1303a87))
; refinement kinding
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(449,14-449,72); use=FStar.Sequence.Base.fsti(449,14-449,72)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_98660dd1aa886eb2cb14918c16c48dc7 @u0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_98660dd1aa886eb2cb14918c16c48dc7 @u0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_98660dd1aa886eb2cb14918c16c48dc7))
  :named refinement_kinding_Tm_refine_98660dd1aa886eb2cb14918c16c48dc7))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,44-191,76); use=FStar.Sequence.Base.fsti(191,44-191,76)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_a469932a9415ae1262add82d475afe2e @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_a469932a9415ae1262add82d475afe2e @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a469932a9415ae1262add82d475afe2e))
  :named refinement_kinding_Tm_refine_a469932a9415ae1262add82d475afe2e))
; refinement kinding
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,50-220,85); use=FStar.Sequence.Base.fsti(220,50-220,85)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_ab942e165deda51058c658372e5bc9fd @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_ab942e165deda51058c658372e5bc9fd @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_ab942e165deda51058c658372e5bc9fd))
  :named refinement_kinding_Tm_refine_ab942e165deda51058c658372e5bc9fd))
; refinement kinding
;;; Fact-ids: Name FStar.Sequence.Permutation.nat_at_most; Namespace FStar.Sequence.Permutation
(assert
 (! ;; def=FStar.Sequence.Permutation.fsti(37,26-37,41); use=FStar.Sequence.Permutation.fsti(37,26-37,41)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c1424615841f28cac7fc34e92b7ff33c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
  :named refinement_kinding_Tm_refine_c1424615841f28cac7fc34e92b7ff33c))
; refinement kinding
;;; Fact-ids: Name FStar.Sequence.Base.index; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,37-72,57); use=FStar.Sequence.Base.fsti(72,37-72,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cbf770e524ca53b6017e68641a1ba216))
  :named refinement_kinding_Tm_refine_cbf770e524ca53b6017e68641a1ba216))
; Name-token correspondence
;;; Fact-ids: Name FStar.Sequence.Base.append; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(90,4-90,10); use=FStar.Sequence.Base.fsti(90,4-90,10)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Sequence.Base.fsti(90,4-90,10); use=FStar.Sequence.Base.fsti(90,4-90,10)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.append@tok @u0) @x1) @x2) @x3)
       (FStar.Sequence.Base.append @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.append@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.Sequence.Base.append @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Sequence.Base.append.1))
    :pattern ((FStar.Sequence.Base.append@tok @u0))
    :qid token_correspondence_FStar.Sequence.Base.append))
  :named token_correspondence_FStar.Sequence.Base.append))
; Name-token correspondence
;;; Fact-ids: Name FStar.Sequence.Base.build; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(81,4-81,9); use=FStar.Sequence.Base.fsti(81,4-81,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Sequence.Base.fsti(81,4-81,9); use=FStar.Sequence.Base.fsti(81,4-81,9)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.build@tok @u0) @x1) @x2) @x3)
       (FStar.Sequence.Base.build @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.build@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.Sequence.Base.build @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Sequence.Base.build.1))
    :pattern ((FStar.Sequence.Base.build@tok @u0))
    :qid token_correspondence_FStar.Sequence.Base.build))
  :named token_correspondence_FStar.Sequence.Base.build))
; Name-token correspondence
;;; Fact-ids: Name FStar.Sequence.Base.equal; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(123,4-123,9); use=FStar.Sequence.Base.fsti(123,4-123,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Sequence.Base.fsti(123,4-123,9); use=FStar.Sequence.Base.fsti(123,4-123,9)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.equal@tok @u0) @x1) @x2) @x3)
       (FStar.Sequence.Base.equal @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.equal@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.Sequence.Base.equal @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Sequence.Base.equal.1))
    :pattern ((FStar.Sequence.Base.equal@tok @u0))
    :qid token_correspondence_FStar.Sequence.Base.equal))
  :named token_correspondence_FStar.Sequence.Base.equal))
; Name-token correspondence
;;; Fact-ids: Name FStar.Sequence.Base.index; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,4-72,9); use=FStar.Sequence.Base.fsti(72,4-72,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Sequence.Base.fsti(72,4-72,9); use=FStar.Sequence.Base.fsti(72,4-72,9)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.index@tok @u0) @x1) @x2) @x3)
       (FStar.Sequence.Base.index @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.index@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Sequence.Base.index.1))
    :pattern ((FStar.Sequence.Base.index@tok @u0))
    :qid token_correspondence_FStar.Sequence.Base.index))
  :named token_correspondence_FStar.Sequence.Base.index))
; Name-token correspondence
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(134,4-134,13); use=FStar.Sequence.Base.fsti(134,4-134,13)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Sequence.Base.fsti(134,4-134,13); use=FStar.Sequence.Base.fsti(134,4-134,13)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.is_prefix@tok @u0) @x1) @x2) @x3)
       (FStar.Sequence.Base.is_prefix @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.is_prefix@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.Sequence.Base.is_prefix @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.Sequence.Base.is_prefix.1))
    :pattern ((FStar.Sequence.Base.is_prefix@tok @u0))
    :qid token_correspondence_FStar.Sequence.Base.is_prefix))
  :named token_correspondence_FStar.Sequence.Base.is_prefix))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.all_seq_facts; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(564,4-564,17); use=FStar.Sequence.Base.fsti(564,4-564,17)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.all_seq_facts @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.all_seq_facts @u0))
    :qid typing_FStar.Sequence.Base.all_seq_facts))
  :named typing_FStar.Sequence.Base.all_seq_facts))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.append; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(90,4-90,10); use=FStar.Sequence.Base.fsti(90,4-90,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1)))
     (HasType (FStar.Sequence.Base.append @u0 @x1 @x2 @x3) (FStar.Sequence.Base.seq @u0 @x1)))
    :pattern ((FStar.Sequence.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sequence.Base.append))
  :named typing_FStar.Sequence.Base.append))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.append_sums_lengths_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(201,12-201,36); use=FStar.Sequence.Base.fsti(201,12-201,36)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.append_sums_lengths_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.append_sums_lengths_fact @u0))
    :qid typing_FStar.Sequence.Base.append_sums_lengths_fact))
  :named typing_FStar.Sequence.Base.append_sums_lengths_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.append_take_drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(527,12-527,44); use=FStar.Sequence.Base.fsti(527,12-527,44)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.append_take_drop_ranks_less_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.append_take_drop_ranks_less_fact @u0))
    :qid typing_FStar.Sequence.Base.append_take_drop_ranks_less_fact))
  :named typing_FStar.Sequence.Base.append_take_drop_ranks_less_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.append_then_take_or_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(412,12-412,41); use=FStar.Sequence.Base.fsti(412,12-412,41)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.squash (FStar.Sequence.Base.append_sums_lengths_fact @u0)))
     (HasType (FStar.Sequence.Base.append_then_take_or_drop_fact @u0 @x1) Prims.prop))
    :pattern ((FStar.Sequence.Base.append_then_take_or_drop_fact @u0 @x1))
    :qid typing_FStar.Sequence.Base.append_then_take_or_drop_fact))
  :named typing_FStar.Sequence.Base.append_then_take_or_drop_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.build; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(81,4-81,9); use=FStar.Sequence.Base.fsti(81,4-81,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
      (HasType @x3 @x1))
     (HasType (FStar.Sequence.Base.build @u0 @x1 @x2 @x3) (FStar.Sequence.Base.seq @u0 @x1)))
    :pattern ((FStar.Sequence.Base.build @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sequence.Base.build))
  :named typing_FStar.Sequence.Base.build))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.build_contains_equiv_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(273,12-273,37); use=FStar.Sequence.Base.fsti(273,12-273,37)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.build_contains_equiv_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.build_contains_equiv_fact @u0))
    :qid typing_FStar.Sequence.Base.build_contains_equiv_fact))
  :named typing_FStar.Sequence.Base.build_contains_equiv_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.build_increments_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(180,12-180,40); use=FStar.Sequence.Base.fsti(180,12-180,40)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.build_increments_length_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.build_increments_length_fact @u0))
    :qid typing_FStar.Sequence.Base.build_increments_length_fact))
  :named typing_FStar.Sequence.Base.build_increments_length_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.contains; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(103,4-103,12); use=FStar.Sequence.Base.fsti(103,4-103,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
      (HasType @x3 @x1))
     (HasType (FStar.Sequence.Base.contains @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Sequence.Base.contains @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sequence.Base.contains))
  :named typing_FStar.Sequence.Base.contains))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(254,12-254,42); use=FStar.Sequence.Base.fsti(254,12-254,42)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.contains_iff_exists_index_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.contains_iff_exists_index_fact @u0))
    :qid typing_FStar.Sequence.Base.contains_iff_exists_index_fact))
  :named typing_FStar.Sequence.Base.contains_iff_exists_index_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.drop; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(115,4-115,8); use=FStar.Sequence.Base.fsti(115,4-115,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u0 @x1 @x2)))
     (HasType (FStar.Sequence.Base.drop @u0 @x1 @x2 @x3) (FStar.Sequence.Base.seq @u0 @x1)))
    :pattern ((FStar.Sequence.Base.drop @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sequence.Base.drop))
  :named typing_FStar.Sequence.Base.drop))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(474,12-474,41); use=FStar.Sequence.Base.fsti(474,12-474,41)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.squash (FStar.Sequence.Base.build_increments_length_fact @u0)))
     (HasType (FStar.Sequence.Base.drop_commutes_with_build_fact @u0 @x1) Prims.prop))
    :pattern ((FStar.Sequence.Base.drop_commutes_with_build_fact @u0 @x1))
    :qid typing_FStar.Sequence.Base.drop_commutes_with_build_fact))
  :named typing_FStar.Sequence.Base.drop_commutes_with_build_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(448,12-448,51); use=FStar.Sequence.Base.fsti(448,12-448,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_refine_98660dd1aa886eb2cb14918c16c48dc7 @u0))
     (HasType (FStar.Sequence.Base.drop_commutes_with_in_range_update_fact @u0 @x1) Prims.prop))
    :pattern ((FStar.Sequence.Base.drop_commutes_with_in_range_update_fact @u0 @x1))
    :qid typing_FStar.Sequence.Base.drop_commutes_with_in_range_update_fact))
  :named typing_FStar.Sequence.Base.drop_commutes_with_in_range_update_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(298,12-298,43); use=FStar.Sequence.Base.fsti(298,12-298,43)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.drop_contains_equiv_exists_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.drop_contains_equiv_exists_fact @u0))
    :qid typing_FStar.Sequence.Base.drop_contains_equiv_exists_fact))
  :named typing_FStar.Sequence.Base.drop_contains_equiv_exists_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(462,12-462,49); use=FStar.Sequence.Base.fsti(462,12-462,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.squash (FStar.Sequence.Base.update_maintains_length_fact @u0)))
     (HasType (FStar.Sequence.Base.drop_ignores_out_of_range_update_fact @u0 @x1) Prims.prop))
    :pattern ((FStar.Sequence.Base.drop_ignores_out_of_range_update_fact @u0 @x1))
    :qid typing_FStar.Sequence.Base.drop_ignores_out_of_range_update_fact))
  :named typing_FStar.Sequence.Base.drop_ignores_out_of_range_update_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.drop_index_offset_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(397,12-397,34); use=FStar.Sequence.Base.fsti(397,12-397,34)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.squash (FStar.Sequence.Base.drop_length_fact @u0)))
     (HasType (FStar.Sequence.Base.drop_index_offset_fact @u0 @x1) Prims.prop))
    :pattern ((FStar.Sequence.Base.drop_index_offset_fact @u0 @x1))
    :qid typing_FStar.Sequence.Base.drop_index_offset_fact))
  :named typing_FStar.Sequence.Base.drop_index_offset_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.drop_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(371,12-371,28); use=FStar.Sequence.Base.fsti(371,12-371,28)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.drop_length_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.drop_length_fact @u0))
    :qid typing_FStar.Sequence.Base.drop_length_fact))
  :named typing_FStar.Sequence.Base.drop_length_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(499,12-499,32); use=FStar.Sequence.Base.fsti(499,12-499,32)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.drop_ranks_less_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.drop_ranks_less_fact @u0))
    :qid typing_FStar.Sequence.Base.drop_ranks_less_fact))
  :named typing_FStar.Sequence.Base.drop_ranks_less_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.drop_then_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(555,12-555,31); use=FStar.Sequence.Base.fsti(555,12-555,31)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.squash (FStar.Sequence.Base.drop_length_fact @u0)))
     (HasType (FStar.Sequence.Base.drop_then_drop_fact @u0 @x1) Prims.prop))
    :pattern ((FStar.Sequence.Base.drop_then_drop_fact @u0 @x1))
    :qid typing_FStar.Sequence.Base.drop_then_drop_fact))
  :named typing_FStar.Sequence.Base.drop_then_drop_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.drop_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(536,12-536,26); use=FStar.Sequence.Base.fsti(536,12-536,26)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.drop_zero_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.drop_zero_fact @u0))
    :qid typing_FStar.Sequence.Base.drop_zero_fact))
  :named typing_FStar.Sequence.Base.drop_zero_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.element_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(489,12-489,35); use=FStar.Sequence.Base.fsti(489,12-489,35)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.element_ranks_less_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.element_ranks_less_fact @u0))
    :qid typing_FStar.Sequence.Base.element_ranks_less_fact))
  :named typing_FStar.Sequence.Base.element_ranks_less_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.empty; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(58,4-58,9); use=FStar.Sequence.Base.fsti(58,4-58,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (FStar.Sequence.Base.empty @u0 @x1) (FStar.Sequence.Base.seq @u0 @x1)))
    :pattern ((FStar.Sequence.Base.empty @u0 @x1))
    :qid typing_FStar.Sequence.Base.empty))
  :named typing_FStar.Sequence.Base.empty))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.empty_doesnt_contain_anything_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(264,12-264,46); use=FStar.Sequence.Base.fsti(264,12-264,46)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.empty_doesnt_contain_anything_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.empty_doesnt_contain_anything_fact @u0))
    :qid typing_FStar.Sequence.Base.empty_doesnt_contain_anything_fact))
  :named typing_FStar.Sequence.Base.empty_doesnt_contain_anything_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.equal; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(123,4-123,9); use=FStar.Sequence.Base.fsti(123,4-123,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1)))
     (HasType (FStar.Sequence.Base.equal @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Sequence.Base.equal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sequence.Base.equal))
  :named typing_FStar.Sequence.Base.equal))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(311,12-311,26); use=FStar.Sequence.Base.fsti(311,12-311,26)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.equal_def_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.equal_def_fact @u0))
    :qid typing_FStar.Sequence.Base.equal_def_fact))
  :named typing_FStar.Sequence.Base.equal_def_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.extensionality_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(323,12-323,31); use=FStar.Sequence.Base.fsti(323,12-323,31)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.extensionality_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.extensionality_fact @u0))
    :qid typing_FStar.Sequence.Base.extensionality_fact))
  :named typing_FStar.Sequence.Base.extensionality_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.index; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,4-72,9); use=FStar.Sequence.Base.fsti(72,4-72,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u0 @x1 @x2)))
     (HasType (FStar.Sequence.Base.index @u0 @x1 @x2 @x3) @x1))
    :pattern ((FStar.Sequence.Base.index @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sequence.Base.index))
  :named typing_FStar.Sequence.Base.index))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(219,12-219,35); use=FStar.Sequence.Base.fsti(219,12-219,35)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.squash (FStar.Sequence.Base.append_sums_lengths_fact @u0)))
     (HasType (FStar.Sequence.Base.index_after_append_fact @u0 @x1) Prims.prop))
    :pattern ((FStar.Sequence.Base.index_after_append_fact @u0 @x1))
    :qid typing_FStar.Sequence.Base.index_after_append_fact))
  :named typing_FStar.Sequence.Base.index_after_append_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(190,12-190,33); use=FStar.Sequence.Base.fsti(190,12-190,33)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.squash (FStar.Sequence.Base.build_increments_length_fact @u0)))
     (HasType (FStar.Sequence.Base.index_into_build_fact @u0 @x1) Prims.prop))
    :pattern ((FStar.Sequence.Base.index_into_build_fact @u0 @x1))
    :qid typing_FStar.Sequence.Base.index_into_build_fact))
  :named typing_FStar.Sequence.Base.index_into_build_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.index_into_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(384,12-384,32); use=FStar.Sequence.Base.fsti(384,12-384,32)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.squash (FStar.Sequence.Base.drop_length_fact @u0)))
     (HasType (FStar.Sequence.Base.index_into_drop_fact @u0 @x1) Prims.prop))
    :pattern ((FStar.Sequence.Base.index_into_drop_fact @u0 @x1))
    :qid typing_FStar.Sequence.Base.index_into_drop_fact))
  :named typing_FStar.Sequence.Base.index_into_drop_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.index_into_singleton_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(209,12-209,37); use=FStar.Sequence.Base.fsti(209,12-209,37)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.squash (FStar.Sequence.Base.singleton_length_one_fact @u0)))
     (HasType (FStar.Sequence.Base.index_into_singleton_fact @u0 @x1) Prims.prop))
    :pattern ((FStar.Sequence.Base.index_into_singleton_fact @u0 @x1))
    :qid typing_FStar.Sequence.Base.index_into_singleton_fact))
  :named typing_FStar.Sequence.Base.index_into_singleton_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.index_into_take_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(361,12-361,32); use=FStar.Sequence.Base.fsti(361,12-361,32)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.squash (FStar.Sequence.Base.take_length_fact @u0)))
     (HasType (FStar.Sequence.Base.index_into_take_fact @u0 @x1) Prims.prop))
    :pattern ((FStar.Sequence.Base.index_into_take_fact @u0 @x1))
    :qid typing_FStar.Sequence.Base.index_into_take_fact))
  :named typing_FStar.Sequence.Base.index_into_take_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(134,4-134,13); use=FStar.Sequence.Base.fsti(134,4-134,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1)))
     (HasType (FStar.Sequence.Base.is_prefix @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Sequence.Base.is_prefix @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sequence.Base.is_prefix))
  :named typing_FStar.Sequence.Base.is_prefix))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(336,12-336,30); use=FStar.Sequence.Base.fsti(336,12-336,30)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.is_prefix_def_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.is_prefix_def_fact @u0))
    :qid typing_FStar.Sequence.Base.is_prefix_def_fact))
  :named typing_FStar.Sequence.Base.is_prefix_def_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.length; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(50,4-50,10); use=FStar.Sequence.Base.fsti(50,4-50,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1)))
     (HasType (FStar.Sequence.Base.length @u0 @x1 @x2) Prims.nat))
    :pattern ((FStar.Sequence.Base.length @u0 @x1 @x2))
    :qid typing_FStar.Sequence.Base.length))
  :named typing_FStar.Sequence.Base.length))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.length_of_empty_is_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(156,12-156,40); use=FStar.Sequence.Base.fsti(156,12-156,40)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.length_of_empty_is_zero_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.length_of_empty_is_zero_fact @u0))
    :qid typing_FStar.Sequence.Base.length_of_empty_is_zero_fact))
  :named typing_FStar.Sequence.Base.length_of_empty_is_zero_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.length_zero_implies_empty_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(164,12-164,42); use=FStar.Sequence.Base.fsti(164,12-164,42)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.length_zero_implies_empty_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.length_zero_implies_empty_fact @u0))
    :qid typing_FStar.Sequence.Base.length_zero_implies_empty_fact))
  :named typing_FStar.Sequence.Base.length_zero_implies_empty_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.rank; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(141,4-141,8); use=FStar.Sequence.Base.fsti(141,4-141,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Sequence.Base.rank @u0 @x1 @x2) @x1))
    :pattern ((FStar.Sequence.Base.rank @u0 @x1 @x2))
    :qid typing_FStar.Sequence.Base.rank))
  :named typing_FStar.Sequence.Base.rank))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.rank_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(480,12-480,25); use=FStar.Sequence.Base.fsti(480,12-480,25)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.rank_def_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.rank_def_fact @u0))
    :qid typing_FStar.Sequence.Base.rank_def_fact))
  :named typing_FStar.Sequence.Base.rank_def_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.seq; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(39,8-39,11); use=FStar.Sequence.Base.fsti(39,8-39,11)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Sequence.Base.seq @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.Sequence.Base.seq @u0 @x1))
    :qid typing_FStar.Sequence.Base.seq))
  :named typing_FStar.Sequence.Base.seq))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.singleton; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(64,4-64,13); use=FStar.Sequence.Base.fsti(64,4-64,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Sequence.Base.singleton @u0 @x1 @x2) (FStar.Sequence.Base.seq @u0 @x1)))
    :pattern ((FStar.Sequence.Base.singleton @u0 @x1 @x2))
    :qid typing_FStar.Sequence.Base.singleton))
  :named typing_FStar.Sequence.Base.singleton))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.singleton_length_one_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(171,12-171,37); use=FStar.Sequence.Base.fsti(171,12-171,37)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.singleton_length_one_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.singleton_length_one_fact @u0))
    :qid typing_FStar.Sequence.Base.singleton_length_one_fact))
  :named typing_FStar.Sequence.Base.singleton_length_one_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.take; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(109,4-109,8); use=FStar.Sequence.Base.fsti(109,4-109,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_05f23a34de0c19792bb8d663201af6cc @u0 @x1 @x2)))
     (HasType (FStar.Sequence.Base.take @u0 @x1 @x2 @x3) (FStar.Sequence.Base.seq @u0 @x1)))
    :pattern ((FStar.Sequence.Base.take @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sequence.Base.take))
  :named typing_FStar.Sequence.Base.take))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(424,12-424,51); use=FStar.Sequence.Base.fsti(424,12-424,51)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_refine_44803f3b37dc634b6eec2723c239d737 @u0))
     (HasType (FStar.Sequence.Base.take_commutes_with_in_range_update_fact @u0 @x1) Prims.prop))
    :pattern ((FStar.Sequence.Base.take_commutes_with_in_range_update_fact @u0 @x1))
    :qid typing_FStar.Sequence.Base.take_commutes_with_in_range_update_fact))
  :named typing_FStar.Sequence.Base.take_commutes_with_in_range_update_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(285,12-285,43); use=FStar.Sequence.Base.fsti(285,12-285,43)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.take_contains_equiv_exists_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.take_contains_equiv_exists_fact @u0))
    :qid typing_FStar.Sequence.Base.take_contains_equiv_exists_fact))
  :named typing_FStar.Sequence.Base.take_contains_equiv_exists_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(436,12-436,49); use=FStar.Sequence.Base.fsti(436,12-436,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Prims.squash (FStar.Sequence.Base.update_maintains_length_fact @u0)))
     (HasType (FStar.Sequence.Base.take_ignores_out_of_range_update_fact @u0 @x1) Prims.prop))
    :pattern ((FStar.Sequence.Base.take_ignores_out_of_range_update_fact @u0 @x1))
    :qid typing_FStar.Sequence.Base.take_ignores_out_of_range_update_fact))
  :named typing_FStar.Sequence.Base.take_ignores_out_of_range_update_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.take_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(348,12-348,28); use=FStar.Sequence.Base.fsti(348,12-348,28)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.take_length_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.take_length_fact @u0))
    :qid typing_FStar.Sequence.Base.take_length_fact))
  :named typing_FStar.Sequence.Base.take_length_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.take_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(512,12-512,32); use=FStar.Sequence.Base.fsti(512,12-512,32)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.take_ranks_less_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.take_ranks_less_fact @u0))
    :qid typing_FStar.Sequence.Base.take_ranks_less_fact))
  :named typing_FStar.Sequence.Base.take_ranks_less_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.take_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(545,12-545,26); use=FStar.Sequence.Base.fsti(545,12-545,26)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.take_zero_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.take_zero_fact @u0))
    :qid typing_FStar.Sequence.Base.take_zero_fact))
  :named typing_FStar.Sequence.Base.take_zero_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.update; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(97,4-97,10); use=FStar.Sequence.Base.fsti(97,4-97,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
      (HasType @x3 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4) (FStar.Sequence.Base.seq @u0 @x1)))
    :pattern ((FStar.Sequence.Base.update @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Sequence.Base.update))
  :named typing_FStar.Sequence.Base.update))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(230,12-230,40); use=FStar.Sequence.Base.fsti(230,12-230,40)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.update_maintains_length_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.update_maintains_length_fact @u0))
    :qid typing_FStar.Sequence.Base.update_maintains_length_fact))
  :named typing_FStar.Sequence.Base.update_maintains_length_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(241,12-241,34); use=FStar.Sequence.Base.fsti(241,12-241,34)
  (forall ((@u0 Universe))
   (! (HasType (FStar.Sequence.Base.update_then_index_fact @u0) Prims.prop)
    :pattern ((FStar.Sequence.Base.update_then_index_fact @u0))
    :qid typing_FStar.Sequence.Base.update_then_index_fact))
  :named typing_FStar.Sequence.Base.update_then_index_fact))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Permutation.index_fun; Namespace FStar.Sequence.Permutation
(assert
 (! ;; def=FStar.Sequence.Permutation.fsti(40,4-40,13); use=FStar.Sequence.Permutation.fsti(40,4-40,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1)))
     (HasType (FStar.Sequence.Permutation.index_fun @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((FStar.Sequence.Permutation.index_fun @u0 @x1 @x2))
    :qid typing_FStar.Sequence.Permutation.index_fun))
  :named typing_FStar.Sequence.Permutation.index_fun))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Permutation.nat_at_most; Namespace FStar.Sequence.Permutation
(assert
 (! ;; def=FStar.Sequence.Permutation.fsti(37,4-37,15); use=FStar.Sequence.Permutation.fsti(37,4-37,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (HasType (FStar.Sequence.Permutation.nat_at_most @x0) (Tm_type U_zero)))
    :pattern ((FStar.Sequence.Permutation.nat_at_most @x0))
    :qid typing_FStar.Sequence.Permutation.nat_at_most))
  :named typing_FStar.Sequence.Permutation.nat_at_most))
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
;;; Fact-ids: Name Prims.l_False; Namespace Prims
(assert
 (! (HasType Prims.l_False Prims.prop) :named typing_Prims.l_False))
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
;;; Fact-ids: Name Prims.l_not; Namespace Prims
(assert
 (! ;; def=Prims.fst(194,5-194,10); use=Prims.fst(194,5-194,10)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.l_not @x0) Prims.prop))
    :pattern ((Prims.l_not @x0))
    :qid typing_Prims.l_not))
  :named typing_Prims.l_not))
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
; typing_Tm_abs_0547a0b7a41ddd08a4dee7e0e4528800
;;; Fact-ids: Name FStar.Sequence.Base.index_into_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(385,45-387,62); use=FStar.Sequence.Base.fsti(385,45-387,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_0547a0b7a41ddd08a4dee7e0e4528800 @u0 @x1 @x2 @x3)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_0547a0b7a41ddd08a4dee7e0e4528800 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_0547a0b7a41ddd08a4dee7e0e4528800))
  :named typing_Tm_abs_0547a0b7a41ddd08a4dee7e0e4528800))
; typing_Tm_abs_0567540a498d367dd4c82d903ec71019
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(450,36-452,56); use=FStar.Sequence.Base.fsti(450,36-452,56)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_0567540a498d367dd4c82d903ec71019 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_0567540a498d367dd4c82d903ec71019 @u0 @x1))
    :qid typing_Tm_abs_0567540a498d367dd4c82d903ec71019))
  :named typing_Tm_abs_0567540a498d367dd4c82d903ec71019))
; typing_Tm_abs_05b275bd502bbe5a76125f9dc399ddf3
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(299,36-301,83); use=FStar.Sequence.Base.fsti(299,36-301,83)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_05b275bd502bbe5a76125f9dc399ddf3 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_05b275bd502bbe5a76125f9dc399ddf3 @u0 @x1))
    :qid typing_Tm_abs_05b275bd502bbe5a76125f9dc399ddf3))
  :named typing_Tm_abs_05b275bd502bbe5a76125f9dc399ddf3))
; typing_Tm_abs_0f68edc689110ec65757bb37ca205f73
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(337,37-341,52); use=FStar.Sequence.Base.fsti(337,37-341,52)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_0f68edc689110ec65757bb37ca205f73 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_0f68edc689110ec65757bb37ca205f73 @u0 @x1))
    :qid typing_Tm_abs_0f68edc689110ec65757bb37ca205f73))
  :named typing_Tm_abs_0f68edc689110ec65757bb37ca205f73))
; typing_Tm_abs_1151c47a1d95c0c6ca34be1d50a8d6e0
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(475,36-476,62); use=FStar.Sequence.Base.fsti(475,36-476,62)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_1151c47a1d95c0c6ca34be1d50a8d6e0 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_1151c47a1d95c0c6ca34be1d50a8d6e0 @u0 @x1))
    :qid typing_Tm_abs_1151c47a1d95c0c6ca34be1d50a8d6e0))
  :named typing_Tm_abs_1151c47a1d95c0c6ca34be1d50a8d6e0))
; typing_Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8
;;; Fact-ids: Name FStar.Sequence.Base.rank_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(481,24-481,61); use=FStar.Sequence.Base.fsti(481,24-481,61)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8 @u0))
    :qid typing_Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8))
  :named typing_Tm_abs_1227f1b2bb6fb3dd0e3b40bab24052d8))
; typing_Tm_abs_128e49cd4bfc24f44b1663478d182ce6
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(437,53-439,37); use=FStar.Sequence.Base.fsti(437,53-439,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_128e49cd4bfc24f44b1663478d182ce6 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_128e49cd4bfc24f44b1663478d182ce6 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_128e49cd4bfc24f44b1663478d182ce6))
  :named typing_Tm_abs_128e49cd4bfc24f44b1663478d182ce6))
; typing_Tm_abs_163806e326ca2b51f157df11d49a36da
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(463,45-465,37); use=FStar.Sequence.Base.fsti(463,45-465,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_163806e326ca2b51f157df11d49a36da @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_163806e326ca2b51f157df11d49a36da @u0 @x1 @x2))
    :qid typing_Tm_abs_163806e326ca2b51f157df11d49a36da))
  :named typing_Tm_abs_163806e326ca2b51f157df11d49a36da))
; typing_Tm_abs_19ec8aaff27090d9e0464fd74e6464d0
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(231,24-232,36); use=FStar.Sequence.Base.fsti(231,24-232,36)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_19ec8aaff27090d9e0464fd74e6464d0 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_19ec8aaff27090d9e0464fd74e6464d0 @u0))
    :qid typing_Tm_abs_19ec8aaff27090d9e0464fd74e6464d0))
  :named typing_Tm_abs_19ec8aaff27090d9e0464fd74e6464d0))
; typing_Tm_abs_1ada9c02d256ad954b52b91efd105150
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(337,24-341,52); use=FStar.Sequence.Base.fsti(337,24-341,52)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_1ada9c02d256ad954b52b91efd105150 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_1ada9c02d256ad954b52b91efd105150 @u0))
    :qid typing_Tm_abs_1ada9c02d256ad954b52b91efd105150))
  :named typing_Tm_abs_1ada9c02d256ad954b52b91efd105150))
; typing_Tm_abs_1bf2820421acd7ed210c109892ba34d9
;;; Fact-ids: Name FStar.Sequence.Base.append_then_take_or_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(413,48-415,73); use=FStar.Sequence.Base.fsti(413,48-415,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_1bf2820421acd7ed210c109892ba34d9 @u0 @x1 @x2)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_1bf2820421acd7ed210c109892ba34d9 @u0 @x1 @x2))
    :qid typing_Tm_abs_1bf2820421acd7ed210c109892ba34d9))
  :named typing_Tm_abs_1bf2820421acd7ed210c109892ba34d9))
; typing_Tm_abs_1c5479f9bcf19a8dcfe9bee1b9ee17fb
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(255,36-256,91); use=FStar.Sequence.Base.fsti(255,36-256,91)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_1c5479f9bcf19a8dcfe9bee1b9ee17fb @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_1c5479f9bcf19a8dcfe9bee1b9ee17fb @u0 @x1))
    :qid typing_Tm_abs_1c5479f9bcf19a8dcfe9bee1b9ee17fb))
  :named typing_Tm_abs_1c5479f9bcf19a8dcfe9bee1b9ee17fb))
; typing_Tm_abs_1f2dda945a978075dcf33fe073bd9975
;;; Fact-ids: Name FStar.Sequence.Base.append_sums_lengths_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(202,37-203,49); use=FStar.Sequence.Base.fsti(202,37-203,49)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_1f2dda945a978075dcf33fe073bd9975 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_1f2dda945a978075dcf33fe073bd9975 @u0 @x1))
    :qid typing_Tm_abs_1f2dda945a978075dcf33fe073bd9975))
  :named typing_Tm_abs_1f2dda945a978075dcf33fe073bd9975))
; typing_Tm_abs_22069a172c56fc0ceb788d820e7b177e
;;; Fact-ids: Name FStar.Sequence.Base.drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(500,24-501,56); use=FStar.Sequence.Base.fsti(500,24-501,56)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_22069a172c56fc0ceb788d820e7b177e @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_22069a172c56fc0ceb788d820e7b177e @u0))
    :qid typing_Tm_abs_22069a172c56fc0ceb788d820e7b177e))
  :named typing_Tm_abs_22069a172c56fc0ceb788d820e7b177e))
; typing_Tm_abs_226980d47f02bb277fa3a3454c1e0d86
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,24-246,59); use=FStar.Sequence.Base.fsti(242,24-246,59)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_226980d47f02bb277fa3a3454c1e0d86 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_226980d47f02bb277fa3a3454c1e0d86 @u0))
    :qid typing_Tm_abs_226980d47f02bb277fa3a3454c1e0d86))
  :named typing_Tm_abs_226980d47f02bb277fa3a3454c1e0d86))
; typing_Tm_abs_23022bb4b3afe68f0d0ef55ef7d16e5c
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,50-223,78); use=FStar.Sequence.Base.fsti(220,50-223,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_23022bb4b3afe68f0d0ef55ef7d16e5c @u0 @x1 @x2 @x3)
     (Tm_arrow_a9d31fb8fc716299b4b825461ca17355 @u0 @x1 @x2 @x3))
    :pattern ((Tm_abs_23022bb4b3afe68f0d0ef55ef7d16e5c @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_23022bb4b3afe68f0d0ef55ef7d16e5c))
  :named typing_Tm_abs_23022bb4b3afe68f0d0ef55ef7d16e5c))
; typing_Tm_abs_25eae9a1fe222cc6d05eb9258c224c9a
;;; Fact-ids: Name FStar.Sequence.Base.drop_then_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(556,45-557,61); use=FStar.Sequence.Base.fsti(556,45-557,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_25eae9a1fe222cc6d05eb9258c224c9a @x0 @u1 @x2 @x3)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_25eae9a1fe222cc6d05eb9258c224c9a @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_25eae9a1fe222cc6d05eb9258c224c9a))
  :named typing_Tm_abs_25eae9a1fe222cc6d05eb9258c224c9a))
; typing_Tm_abs_2ef6e4784b6dcb645a47e378db89730c
;;; Fact-ids: Name FStar.Sequence.Base.build_contains_equiv_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(274,44-275,56); use=FStar.Sequence.Base.fsti(274,44-275,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_2ef6e4784b6dcb645a47e378db89730c @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_2ef6e4784b6dcb645a47e378db89730c @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_2ef6e4784b6dcb645a47e378db89730c))
  :named typing_Tm_abs_2ef6e4784b6dcb645a47e378db89730c))
; typing_Tm_abs_302d626478169f0b02fc58261f2406b3
;;; Fact-ids: Name FStar.Sequence.Base.index_into_take_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(362,24-364,62); use=FStar.Sequence.Base.fsti(362,24-364,62)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_302d626478169f0b02fc58261f2406b3 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_302d626478169f0b02fc58261f2406b3 @u0))
    :qid typing_Tm_abs_302d626478169f0b02fc58261f2406b3))
  :named typing_Tm_abs_302d626478169f0b02fc58261f2406b3))
; typing_Tm_abs_32496a3b09f953599fe1c9eea11881e1
;;; Fact-ids: Name FStar.Sequence.Base.drop_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(537,36-538,27); use=FStar.Sequence.Base.fsti(537,36-538,27)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_32496a3b09f953599fe1c9eea11881e1 @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_32496a3b09f953599fe1c9eea11881e1 @u0 @x1 @x2))
    :qid typing_Tm_abs_32496a3b09f953599fe1c9eea11881e1))
  :named typing_Tm_abs_32496a3b09f953599fe1c9eea11881e1))
; typing_Tm_abs_32fd72341335f10c0ef8c0af529a105b
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(437,53-439,37); use=FStar.Sequence.Base.fsti(437,53-439,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_32fd72341335f10c0ef8c0af529a105b @x0 @u1 @x2 @x3 @x4)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_32fd72341335f10c0ef8c0af529a105b @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_32fd72341335f10c0ef8c0af529a105b))
  :named typing_Tm_abs_32fd72341335f10c0ef8c0af529a105b))
; typing_Tm_abs_35539c5642d9f42cc134fab540dd470b
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(450,53-452,56); use=FStar.Sequence.Base.fsti(450,53-452,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_35539c5642d9f42cc134fab540dd470b @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_35539c5642d9f42cc134fab540dd470b @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_35539c5642d9f42cc134fab540dd470b))
  :named typing_Tm_abs_35539c5642d9f42cc134fab540dd470b))
; typing_Tm_abs_35b18bb466d94cee8611661b19248d4a
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(340,7-341,52); use=FStar.Sequence.Base.fsti(340,7-341,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_35b18bb466d94cee8611661b19248d4a @u0 @x1 @x2 @x3)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_35b18bb466d94cee8611661b19248d4a @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_35b18bb466d94cee8611661b19248d4a))
  :named typing_Tm_abs_35b18bb466d94cee8611661b19248d4a))
; typing_Tm_abs_37206327e5cf6912d430e1af86a052b1
;;; Fact-ids: Name FStar.Sequence.Base.build_contains_equiv_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(274,44-275,56); use=FStar.Sequence.Base.fsti(274,44-275,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_37206327e5cf6912d430e1af86a052b1 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_37206327e5cf6912d430e1af86a052b1 @x0 @u1 @x2))
    :qid typing_Tm_abs_37206327e5cf6912d430e1af86a052b1))
  :named typing_Tm_abs_37206327e5cf6912d430e1af86a052b1))
; typing_Tm_abs_3742d8b903757a0a84a57d79ddbd78fe
;;; Fact-ids: Name FStar.Sequence.Base.drop_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(372,36-374,54); use=FStar.Sequence.Base.fsti(372,36-374,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_3742d8b903757a0a84a57d79ddbd78fe @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_3742d8b903757a0a84a57d79ddbd78fe @u0 @x1 @x2))
    :qid typing_Tm_abs_3742d8b903757a0a84a57d79ddbd78fe))
  :named typing_Tm_abs_3742d8b903757a0a84a57d79ddbd78fe))
; typing_Tm_abs_38047181deb5d94353d248ded165b7c7
;;; Fact-ids: Name FStar.Sequence.Base.index_into_take_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(362,45-364,62); use=FStar.Sequence.Base.fsti(362,45-364,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_38047181deb5d94353d248ded165b7c7 @x0 @u1 @x2 @x3)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_38047181deb5d94353d248ded165b7c7 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_38047181deb5d94353d248ded165b7c7))
  :named typing_Tm_abs_38047181deb5d94353d248ded165b7c7))
; typing_Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(450,24-452,56); use=FStar.Sequence.Base.fsti(450,24-452,56)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a @u0))
    :qid typing_Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a))
  :named typing_Tm_abs_3b0d110d15f0438cc0924bfd9e5d4f0a))
; typing_Tm_abs_3d6c4ade4f10fee97b2484384d37b647
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(286,36-288,82); use=FStar.Sequence.Base.fsti(286,36-288,82)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_3d6c4ade4f10fee97b2484384d37b647 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_3d6c4ade4f10fee97b2484384d37b647 @u0 @x1))
    :qid typing_Tm_abs_3d6c4ade4f10fee97b2484384d37b647))
  :named typing_Tm_abs_3d6c4ade4f10fee97b2484384d37b647))
; typing_Tm_abs_3f61847578758d35759ddb879673a3ba
;;; Fact-ids: Name FStar.Sequence.Base.length_of_empty_is_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(157,2-157,67); use=FStar.Sequence.Base.fsti(157,2-157,67)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_3f61847578758d35759ddb879673a3ba @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_3f61847578758d35759ddb879673a3ba @u0))
    :qid typing_Tm_abs_3f61847578758d35759ddb879673a3ba))
  :named typing_Tm_abs_3f61847578758d35759ddb879673a3ba))
; typing_Tm_abs_3fa0ad8b26c83a3c13c48a1994dd3194
;;; Fact-ids: Name FStar.Sequence.Base.append_take_drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(528,36-529,80); use=FStar.Sequence.Base.fsti(528,36-529,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_3fa0ad8b26c83a3c13c48a1994dd3194 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_3fa0ad8b26c83a3c13c48a1994dd3194 @u0 @x1))
    :qid typing_Tm_abs_3fa0ad8b26c83a3c13c48a1994dd3194))
  :named typing_Tm_abs_3fa0ad8b26c83a3c13c48a1994dd3194))
; typing_Tm_abs_431f1bb3b516852ea68e0e6ab7eee31e
;;; Fact-ids: Name FStar.Sequence.Base.element_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(490,36-491,47); use=FStar.Sequence.Base.fsti(490,36-491,47)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_431f1bb3b516852ea68e0e6ab7eee31e @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_431f1bb3b516852ea68e0e6ab7eee31e @u0 @x1 @x2))
    :qid typing_Tm_abs_431f1bb3b516852ea68e0e6ab7eee31e))
  :named typing_Tm_abs_431f1bb3b516852ea68e0e6ab7eee31e))
; typing_Tm_abs_43f22e9132fb58a8711b38c8198c2c68
;;; Fact-ids: Name FStar.Sequence.Base.empty_doesnt_contain_anything_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(265,24-265,79); use=FStar.Sequence.Base.fsti(265,24-265,79)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_43f22e9132fb58a8711b38c8198c2c68 @x0 @u1)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_43f22e9132fb58a8711b38c8198c2c68 @x0 @u1))
    :qid typing_Tm_abs_43f22e9132fb58a8711b38c8198c2c68))
  :named typing_Tm_abs_43f22e9132fb58a8711b38c8198c2c68))
; typing_Tm_abs_44b226c12a2b48ec18f1faf0c8b4ab99
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(450,53-452,56); use=FStar.Sequence.Base.fsti(450,53-452,56)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_44b226c12a2b48ec18f1faf0c8b4ab99 @x0 @u1 @x2 @x3 @x4)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_44b226c12a2b48ec18f1faf0c8b4ab99 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_44b226c12a2b48ec18f1faf0c8b4ab99))
  :named typing_Tm_abs_44b226c12a2b48ec18f1faf0c8b4ab99))
; typing_Tm_abs_45500d2682a3310c264f56d5dacb9b43
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(475,44-476,62); use=FStar.Sequence.Base.fsti(475,44-476,62)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_45500d2682a3310c264f56d5dacb9b43 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_45500d2682a3310c264f56d5dacb9b43 @x0 @u1 @x2))
    :qid typing_Tm_abs_45500d2682a3310c264f56d5dacb9b43))
  :named typing_Tm_abs_45500d2682a3310c264f56d5dacb9b43))
; typing_Tm_abs_46c2f10008cabfdc19a17a45d77ae776
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(437,36-439,37); use=FStar.Sequence.Base.fsti(437,36-439,37)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_46c2f10008cabfdc19a17a45d77ae776 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_46c2f10008cabfdc19a17a45d77ae776 @u0 @x1))
    :qid typing_Tm_abs_46c2f10008cabfdc19a17a45d77ae776))
  :named typing_Tm_abs_46c2f10008cabfdc19a17a45d77ae776))
; typing_Tm_abs_48397b3a28299541507a2be40c84d3d1
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(437,45-439,37); use=FStar.Sequence.Base.fsti(437,45-439,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_48397b3a28299541507a2be40c84d3d1 @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_48397b3a28299541507a2be40c84d3d1 @u0 @x1 @x2))
    :qid typing_Tm_abs_48397b3a28299541507a2be40c84d3d1))
  :named typing_Tm_abs_48397b3a28299541507a2be40c84d3d1))
; typing_Tm_abs_4868be7d593c50694a0c86cba212f1e0
;;; Fact-ids: Name FStar.Sequence.Base.build_increments_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(181,24-182,37); use=FStar.Sequence.Base.fsti(181,24-182,37)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_4868be7d593c50694a0c86cba212f1e0 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_4868be7d593c50694a0c86cba212f1e0 @u0))
    :qid typing_Tm_abs_4868be7d593c50694a0c86cba212f1e0))
  :named typing_Tm_abs_4868be7d593c50694a0c86cba212f1e0))
; typing_Tm_abs_4b38e8771f80643b2dc6e12f74a1057c
;;; Fact-ids: Name FStar.Sequence.Base.extensionality_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(324,36-325,24); use=FStar.Sequence.Base.fsti(324,36-325,24)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_4b38e8771f80643b2dc6e12f74a1057c @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_4b38e8771f80643b2dc6e12f74a1057c @u0 @x1))
    :qid typing_Tm_abs_4b38e8771f80643b2dc6e12f74a1057c))
  :named typing_Tm_abs_4b38e8771f80643b2dc6e12f74a1057c))
; typing_Tm_abs_4e1d22fbb8c9897184de820b62c02550
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(426,53-428,50); use=FStar.Sequence.Base.fsti(426,53-428,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_4e1d22fbb8c9897184de820b62c02550 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_4e1d22fbb8c9897184de820b62c02550 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_4e1d22fbb8c9897184de820b62c02550))
  :named typing_Tm_abs_4e1d22fbb8c9897184de820b62c02550))
; typing_Tm_abs_4e7dedf32184306271715862156c3c04
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(426,24-428,50); use=FStar.Sequence.Base.fsti(426,24-428,50)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_4e7dedf32184306271715862156c3c04 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_4e7dedf32184306271715862156c3c04 @u0))
    :qid typing_Tm_abs_4e7dedf32184306271715862156c3c04))
  :named typing_Tm_abs_4e7dedf32184306271715862156c3c04))
; typing_Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,24-194,59); use=FStar.Sequence.Base.fsti(191,24-194,59)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58 @u0))
    :qid typing_Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58))
  :named typing_Tm_abs_4f1cf19f9e2f4a93afe64ac58adaeb58))
; typing_Tm_abs_50fe357bd8893ddee0c8a682b5d7d3b6
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,36-246,59); use=FStar.Sequence.Base.fsti(242,36-246,59)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_50fe357bd8893ddee0c8a682b5d7d3b6 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_50fe357bd8893ddee0c8a682b5d7d3b6 @u0 @x1))
    :qid typing_Tm_abs_50fe357bd8893ddee0c8a682b5d7d3b6))
  :named typing_Tm_abs_50fe357bd8893ddee0c8a682b5d7d3b6))
; typing_Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd
;;; Fact-ids: Name FStar.Sequence.Base.drop_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(372,24-374,54); use=FStar.Sequence.Base.fsti(372,24-374,54)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd @u0))
    :qid typing_Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd))
  :named typing_Tm_abs_5207b1ed9c6c6cb35959c539dd74f5fd))
; typing_Tm_abs_529cc047b7fe0d013db7fc528d950c3a
;;; Fact-ids: Name FStar.Sequence.Base.append_take_drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(528,45-529,80); use=FStar.Sequence.Base.fsti(528,45-529,80)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_529cc047b7fe0d013db7fc528d950c3a @x0 @u1 @x2 @x3)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_529cc047b7fe0d013db7fc528d950c3a @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_529cc047b7fe0d013db7fc528d950c3a))
  :named typing_Tm_abs_529cc047b7fe0d013db7fc528d950c3a))
; typing_Tm_abs_530758dbb0ba1d484373525421a7f98a
;;; Fact-ids: Name FStar.Sequence.Base.take_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(349,36-350,43); use=FStar.Sequence.Base.fsti(349,36-350,43)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_530758dbb0ba1d484373525421a7f98a @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_530758dbb0ba1d484373525421a7f98a @u0 @x1))
    :qid typing_Tm_abs_530758dbb0ba1d484373525421a7f98a))
  :named typing_Tm_abs_530758dbb0ba1d484373525421a7f98a))
; typing_Tm_abs_556ab7ab1e52a957c45672d87ed311e8
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(463,24-465,37); use=FStar.Sequence.Base.fsti(463,24-465,37)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_556ab7ab1e52a957c45672d87ed311e8 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_556ab7ab1e52a957c45672d87ed311e8 @u0))
    :qid typing_Tm_abs_556ab7ab1e52a957c45672d87ed311e8))
  :named typing_Tm_abs_556ab7ab1e52a957c45672d87ed311e8))
; typing_Tm_abs_5ab85dc9a0f1d91e16b4edecb270a19e
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(426,36-428,50); use=FStar.Sequence.Base.fsti(426,36-428,50)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_5ab85dc9a0f1d91e16b4edecb270a19e @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_5ab85dc9a0f1d91e16b4edecb270a19e @u0 @x1))
    :qid typing_Tm_abs_5ab85dc9a0f1d91e16b4edecb270a19e))
  :named typing_Tm_abs_5ab85dc9a0f1d91e16b4edecb270a19e))
; typing_Tm_abs_5b0af2a1c600c23397bd9d829ce73620
;;; Fact-ids: Name FStar.Sequence.Base.build_contains_equiv_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(274,36-275,56); use=FStar.Sequence.Base.fsti(274,36-275,56)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_5b0af2a1c600c23397bd9d829ce73620 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_5b0af2a1c600c23397bd9d829ce73620 @u0 @x1))
    :qid typing_Tm_abs_5b0af2a1c600c23397bd9d829ce73620))
  :named typing_Tm_abs_5b0af2a1c600c23397bd9d829ce73620))
; typing_Tm_abs_5e78151d7301297d71545b00b99d1755
;;; Fact-ids: Name FStar.Sequence.Base.take_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(546,36-547,31); use=FStar.Sequence.Base.fsti(546,36-547,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_5e78151d7301297d71545b00b99d1755 @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_5e78151d7301297d71545b00b99d1755 @u0 @x1 @x2))
    :qid typing_Tm_abs_5e78151d7301297d71545b00b99d1755))
  :named typing_Tm_abs_5e78151d7301297d71545b00b99d1755))
; typing_Tm_abs_5f54611748f16fa67cb919aa85e273bb
;;; Fact-ids: Name FStar.Sequence.Base.take_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(349,24-350,43); use=FStar.Sequence.Base.fsti(349,24-350,43)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_5f54611748f16fa67cb919aa85e273bb @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_5f54611748f16fa67cb919aa85e273bb @u0))
    :qid typing_Tm_abs_5f54611748f16fa67cb919aa85e273bb))
  :named typing_Tm_abs_5f54611748f16fa67cb919aa85e273bb))
; typing_Tm_abs_60a5e4ff4d5b4a5d7fe79d2e2974c1f0
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(426,53-428,50); use=FStar.Sequence.Base.fsti(426,53-428,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_60a5e4ff4d5b4a5d7fe79d2e2974c1f0 @x0 @u1 @x2 @x3 @x4)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_60a5e4ff4d5b4a5d7fe79d2e2974c1f0 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_60a5e4ff4d5b4a5d7fe79d2e2974c1f0))
  :named typing_Tm_abs_60a5e4ff4d5b4a5d7fe79d2e2974c1f0))
; typing_Tm_abs_6165a8c8ae37ad9a45154b0fd0623966
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(299,60-301,83); use=FStar.Sequence.Base.fsti(299,60-301,83)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_6165a8c8ae37ad9a45154b0fd0623966 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_6165a8c8ae37ad9a45154b0fd0623966 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_6165a8c8ae37ad9a45154b0fd0623966))
  :named typing_Tm_abs_6165a8c8ae37ad9a45154b0fd0623966))
; typing_Tm_abs_6321ebe28421a66eb05066f6944ded6c
;;; Fact-ids: Name FStar.Sequence.Base.drop_index_offset_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(398,45-400,68); use=FStar.Sequence.Base.fsti(398,45-400,68)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_6321ebe28421a66eb05066f6944ded6c @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_6321ebe28421a66eb05066f6944ded6c @u0 @x1 @x2))
    :qid typing_Tm_abs_6321ebe28421a66eb05066f6944ded6c))
  :named typing_Tm_abs_6321ebe28421a66eb05066f6944ded6c))
; typing_Tm_abs_64aa22b2c983112b763b0cb478d22dd3
;;; Fact-ids: Name FStar.Sequence.Base.length_zero_implies_empty_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(165,24-165,83); use=FStar.Sequence.Base.fsti(165,24-165,83)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_64aa22b2c983112b763b0cb478d22dd3 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_64aa22b2c983112b763b0cb478d22dd3 @u0))
    :qid typing_Tm_abs_64aa22b2c983112b763b0cb478d22dd3))
  :named typing_Tm_abs_64aa22b2c983112b763b0cb478d22dd3))
; typing_Tm_abs_65b424fe635f03728a0a355c8501d87e
;;; Fact-ids: Name FStar.Sequence.Base.append_take_drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(528,24-529,80); use=FStar.Sequence.Base.fsti(528,24-529,80)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_65b424fe635f03728a0a355c8501d87e @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_65b424fe635f03728a0a355c8501d87e @u0))
    :qid typing_Tm_abs_65b424fe635f03728a0a355c8501d87e))
  :named typing_Tm_abs_65b424fe635f03728a0a355c8501d87e))
; typing_Tm_abs_66bbee83506544a8138fef5619f415b9
;;; Fact-ids: Name FStar.Sequence.Base.drop_index_offset_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(398,24-400,68); use=FStar.Sequence.Base.fsti(398,24-400,68)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_66bbee83506544a8138fef5619f415b9 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_66bbee83506544a8138fef5619f415b9 @u0))
    :qid typing_Tm_abs_66bbee83506544a8138fef5619f415b9))
  :named typing_Tm_abs_66bbee83506544a8138fef5619f415b9))
; typing_Tm_abs_6c48df9c39f9a0742957bb80259acd6b
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(286,24-288,82); use=FStar.Sequence.Base.fsti(286,24-288,82)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_6c48df9c39f9a0742957bb80259acd6b @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_6c48df9c39f9a0742957bb80259acd6b @u0))
    :qid typing_Tm_abs_6c48df9c39f9a0742957bb80259acd6b))
  :named typing_Tm_abs_6c48df9c39f9a0742957bb80259acd6b))
; typing_Tm_abs_6da5fcb3535a6ceba4e0a7f3074522bb
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,36-194,59); use=FStar.Sequence.Base.fsti(191,36-194,59)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_6da5fcb3535a6ceba4e0a7f3074522bb @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_6da5fcb3535a6ceba4e0a7f3074522bb @u0 @x1))
    :qid typing_Tm_abs_6da5fcb3535a6ceba4e0a7f3074522bb))
  :named typing_Tm_abs_6da5fcb3535a6ceba4e0a7f3074522bb))
; typing_Tm_abs_70280b6c57e696921cb5cfdce2479e09
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(475,24-476,62); use=FStar.Sequence.Base.fsti(475,24-476,62)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_70280b6c57e696921cb5cfdce2479e09 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_70280b6c57e696921cb5cfdce2479e09 @u0))
    :qid typing_Tm_abs_70280b6c57e696921cb5cfdce2479e09))
  :named typing_Tm_abs_70280b6c57e696921cb5cfdce2479e09))
; typing_Tm_abs_74cf89a5d1d287cea6f264d7eb30944a
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(299,24-301,83); use=FStar.Sequence.Base.fsti(299,24-301,83)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_74cf89a5d1d287cea6f264d7eb30944a @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_74cf89a5d1d287cea6f264d7eb30944a @u0))
    :qid typing_Tm_abs_74cf89a5d1d287cea6f264d7eb30944a))
  :named typing_Tm_abs_74cf89a5d1d287cea6f264d7eb30944a))
; typing_Tm_abs_77e3f799c45ca981ff495ec46bfdabc8
;;; Fact-ids: Name FStar.Sequence.Base.take_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(513,36-514,50); use=FStar.Sequence.Base.fsti(513,36-514,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_77e3f799c45ca981ff495ec46bfdabc8 @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_77e3f799c45ca981ff495ec46bfdabc8 @u0 @x1 @x2))
    :qid typing_Tm_abs_77e3f799c45ca981ff495ec46bfdabc8))
  :named typing_Tm_abs_77e3f799c45ca981ff495ec46bfdabc8))
; typing_Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037
;;; Fact-ids: Name FStar.Sequence.Base.append_sums_lengths_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(202,24-203,49); use=FStar.Sequence.Base.fsti(202,24-203,49)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037 @u0))
    :qid typing_Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037))
  :named typing_Tm_abs_7a271b3ae0c2cbdc8fa904c35ddad037))
; typing_Tm_abs_7ab6fce5c4b735583e2db5ac4372cb18
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(231,59-232,36); use=FStar.Sequence.Base.fsti(231,59-232,36)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_7ab6fce5c4b735583e2db5ac4372cb18 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_7ab6fce5c4b735583e2db5ac4372cb18 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_7ab6fce5c4b735583e2db5ac4372cb18))
  :named typing_Tm_abs_7ab6fce5c4b735583e2db5ac4372cb18))
; typing_Tm_abs_7d7c2308853335e5f6a27bb57b44091c
;;; Fact-ids: Name FStar.Sequence.Base.build_increments_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(181,36-182,37); use=FStar.Sequence.Base.fsti(181,36-182,37)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_7d7c2308853335e5f6a27bb57b44091c @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_7d7c2308853335e5f6a27bb57b44091c @u0 @x1))
    :qid typing_Tm_abs_7d7c2308853335e5f6a27bb57b44091c))
  :named typing_Tm_abs_7d7c2308853335e5f6a27bb57b44091c))
; typing_Tm_abs_7e05f2d5a5129f3c06c43e09003184b9
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(463,36-465,37); use=FStar.Sequence.Base.fsti(463,36-465,37)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_7e05f2d5a5129f3c06c43e09003184b9 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_7e05f2d5a5129f3c06c43e09003184b9 @u0 @x1))
    :qid typing_Tm_abs_7e05f2d5a5129f3c06c43e09003184b9))
  :named typing_Tm_abs_7e05f2d5a5129f3c06c43e09003184b9))
; typing_Tm_abs_7fa1a79b8eccc2c1d7b124b4bc05c797
;;; Fact-ids: Name FStar.Sequence.Base.append_then_take_or_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(413,36-415,73); use=FStar.Sequence.Base.fsti(413,36-415,73)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_7fa1a79b8eccc2c1d7b124b4bc05c797 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_7fa1a79b8eccc2c1d7b124b4bc05c797 @u0 @x1))
    :qid typing_Tm_abs_7fa1a79b8eccc2c1d7b124b4bc05c797))
  :named typing_Tm_abs_7fa1a79b8eccc2c1d7b124b4bc05c797))
; typing_Tm_abs_8440569061514a0025d171368b61c6a7
;;; Fact-ids: Name FStar.Sequence.Base.drop_index_offset_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(398,36-400,68); use=FStar.Sequence.Base.fsti(398,36-400,68)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_8440569061514a0025d171368b61c6a7 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_8440569061514a0025d171368b61c6a7 @u0 @x1))
    :qid typing_Tm_abs_8440569061514a0025d171368b61c6a7))
  :named typing_Tm_abs_8440569061514a0025d171368b61c6a7))
; typing_Tm_abs_86473cec78b2ecfc16387058cf9f8d0e
;;; Fact-ids: Name FStar.Sequence.Base.empty_doesnt_contain_anything_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(265,24-265,79); use=FStar.Sequence.Base.fsti(265,24-265,79)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_86473cec78b2ecfc16387058cf9f8d0e @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_86473cec78b2ecfc16387058cf9f8d0e @u0))
    :qid typing_Tm_abs_86473cec78b2ecfc16387058cf9f8d0e))
  :named typing_Tm_abs_86473cec78b2ecfc16387058cf9f8d0e))
; typing_Tm_abs_8656d0aba98f76ebb9ef7d8a5d647368
;;; Fact-ids: Name FStar.Sequence.Base.take_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(513,36-514,50); use=FStar.Sequence.Base.fsti(513,36-514,50)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_8656d0aba98f76ebb9ef7d8a5d647368 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_8656d0aba98f76ebb9ef7d8a5d647368 @u0 @x1))
    :qid typing_Tm_abs_8656d0aba98f76ebb9ef7d8a5d647368))
  :named typing_Tm_abs_8656d0aba98f76ebb9ef7d8a5d647368))
; typing_Tm_abs_8794469bccccb773071734484935a62f
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,37-223,78); use=FStar.Sequence.Base.fsti(220,37-223,78)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_8794469bccccb773071734484935a62f @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_8794469bccccb773071734484935a62f @u0 @x1))
    :qid typing_Tm_abs_8794469bccccb773071734484935a62f))
  :named typing_Tm_abs_8794469bccccb773071734484935a62f))
; typing_Tm_abs_89bea7ef285f273994c80cbba3bda413
;;; Fact-ids: Name FStar.Sequence.Base.singleton_length_one_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(172,24-172,88); use=FStar.Sequence.Base.fsti(172,24-172,88)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_89bea7ef285f273994c80cbba3bda413 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_89bea7ef285f273994c80cbba3bda413 @u0))
    :qid typing_Tm_abs_89bea7ef285f273994c80cbba3bda413))
  :named typing_Tm_abs_89bea7ef285f273994c80cbba3bda413))
; typing_Tm_abs_8ab219905b6c2f98afdea0d8a2581dda
;;; Fact-ids: Name FStar.Sequence.Base.drop_then_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(556,45-557,61); use=FStar.Sequence.Base.fsti(556,45-557,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_8ab219905b6c2f98afdea0d8a2581dda @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_8ab219905b6c2f98afdea0d8a2581dda @u0 @x1 @x2))
    :qid typing_Tm_abs_8ab219905b6c2f98afdea0d8a2581dda))
  :named typing_Tm_abs_8ab219905b6c2f98afdea0d8a2581dda))
; typing_Tm_abs_8bc5af8684eff111cd1ad6357c930d7f
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(286,60-288,82); use=FStar.Sequence.Base.fsti(286,60-288,82)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_8bc5af8684eff111cd1ad6357c930d7f @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_8bc5af8684eff111cd1ad6357c930d7f @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_8bc5af8684eff111cd1ad6357c930d7f))
  :named typing_Tm_abs_8bc5af8684eff111cd1ad6357c930d7f))
; typing_Tm_abs_8d358181fb543677b26f55a7904e4031
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,24-223,78); use=FStar.Sequence.Base.fsti(220,24-223,78)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_8d358181fb543677b26f55a7904e4031 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_8d358181fb543677b26f55a7904e4031 @u0))
    :qid typing_Tm_abs_8d358181fb543677b26f55a7904e4031))
  :named typing_Tm_abs_8d358181fb543677b26f55a7904e4031))
; typing_Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(301,4-301,83); use=FStar.Sequence.Base.fsti(301,4-301,83)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653 @x0 @u1 @x2 @x3 @x4)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653))
  :named typing_Tm_abs_8dc58f300efe2e7c4d3aafa7ffc0d653))
; typing_Tm_abs_940318dac7c9fbeb9235d3c706dcc951
;;; Fact-ids: Name FStar.Sequence.Base.length_zero_implies_empty_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(165,24-165,83); use=FStar.Sequence.Base.fsti(165,24-165,83)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_940318dac7c9fbeb9235d3c706dcc951 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_940318dac7c9fbeb9235d3c706dcc951 @u0 @x1))
    :qid typing_Tm_abs_940318dac7c9fbeb9235d3c706dcc951))
  :named typing_Tm_abs_940318dac7c9fbeb9235d3c706dcc951))
; typing_Tm_abs_95ad888ae7effdf97daaf92bebe22cb9
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(312,24-316,60); use=FStar.Sequence.Base.fsti(312,24-316,60)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_95ad888ae7effdf97daaf92bebe22cb9 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_95ad888ae7effdf97daaf92bebe22cb9 @u0))
    :qid typing_Tm_abs_95ad888ae7effdf97daaf92bebe22cb9))
  :named typing_Tm_abs_95ad888ae7effdf97daaf92bebe22cb9))
; typing_Tm_abs_95c6a6821f6329719244f46e2ba9aa8a
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,44-194,59); use=FStar.Sequence.Base.fsti(191,44-194,59)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_95c6a6821f6329719244f46e2ba9aa8a @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_95c6a6821f6329719244f46e2ba9aa8a @x0 @u1 @x2))
    :qid typing_Tm_abs_95c6a6821f6329719244f46e2ba9aa8a))
  :named typing_Tm_abs_95c6a6821f6329719244f46e2ba9aa8a))
; typing_Tm_abs_96792c5777f7fa46c8f5fca86cb30c51
;;; Fact-ids: Name FStar.Sequence.Base.drop_index_offset_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(398,45-400,68); use=FStar.Sequence.Base.fsti(398,45-400,68)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_96792c5777f7fa46c8f5fca86cb30c51 @x0 @u1 @x2 @x3)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_96792c5777f7fa46c8f5fca86cb30c51 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_96792c5777f7fa46c8f5fca86cb30c51))
  :named typing_Tm_abs_96792c5777f7fa46c8f5fca86cb30c51))
; typing_Tm_abs_9965cdfdd50a12cba25658da3720da53
;;; Fact-ids: Name FStar.Sequence.Base.index_after_append_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(220,50-223,78); use=FStar.Sequence.Base.fsti(220,50-223,78)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_9965cdfdd50a12cba25658da3720da53 @u0 @x1 @x2)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_9965cdfdd50a12cba25658da3720da53 @u0 @x1 @x2))
    :qid typing_Tm_abs_9965cdfdd50a12cba25658da3720da53))
  :named typing_Tm_abs_9965cdfdd50a12cba25658da3720da53))
; typing_Tm_abs_9972f1508e792e8287662a25b07152b3
;;; Fact-ids: Name FStar.Sequence.Base.take_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(546,36-547,31); use=FStar.Sequence.Base.fsti(546,36-547,31)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_9972f1508e792e8287662a25b07152b3 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_9972f1508e792e8287662a25b07152b3 @u0 @x1))
    :qid typing_Tm_abs_9972f1508e792e8287662a25b07152b3))
  :named typing_Tm_abs_9972f1508e792e8287662a25b07152b3))
; typing_Tm_abs_9adfac6f43f92f35f2e1270e8c846999
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,67-246,59); use=FStar.Sequence.Base.fsti(242,67-246,59)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_9adfac6f43f92f35f2e1270e8c846999 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_9adfac6f43f92f35f2e1270e8c846999 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_9adfac6f43f92f35f2e1270e8c846999))
  :named typing_Tm_abs_9adfac6f43f92f35f2e1270e8c846999))
; typing_Tm_abs_9d94edcb77915b61ad1f5d7b495a65d3
;;; Fact-ids: Name FStar.Sequence.Base.drop_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(372,36-374,54); use=FStar.Sequence.Base.fsti(372,36-374,54)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_9d94edcb77915b61ad1f5d7b495a65d3 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_9d94edcb77915b61ad1f5d7b495a65d3 @u0 @x1))
    :qid typing_Tm_abs_9d94edcb77915b61ad1f5d7b495a65d3))
  :named typing_Tm_abs_9d94edcb77915b61ad1f5d7b495a65d3))
; typing_Tm_abs_9ead8e6cde55e30081a5ecd79dade35b
;;; Fact-ids: Name FStar.Sequence.Base.index_into_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(385,24-387,62); use=FStar.Sequence.Base.fsti(385,24-387,62)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_9ead8e6cde55e30081a5ecd79dade35b @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_9ead8e6cde55e30081a5ecd79dade35b @u0))
    :qid typing_Tm_abs_9ead8e6cde55e30081a5ecd79dade35b))
  :named typing_Tm_abs_9ead8e6cde55e30081a5ecd79dade35b))
; typing_Tm_abs_9f5c2f6307be795fceb49c4d3977cca5
;;; Fact-ids: Name FStar.Sequence.Base.drop_then_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(556,24-557,61); use=FStar.Sequence.Base.fsti(556,24-557,61)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_9f5c2f6307be795fceb49c4d3977cca5 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_9f5c2f6307be795fceb49c4d3977cca5 @u0))
    :qid typing_Tm_abs_9f5c2f6307be795fceb49c4d3977cca5))
  :named typing_Tm_abs_9f5c2f6307be795fceb49c4d3977cca5))
; typing_Tm_abs_a2956f6222d1cd552e85c7df67ba2e4b
;;; Fact-ids: Name FStar.Sequence.Base.append_sums_lengths_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(202,37-203,49); use=FStar.Sequence.Base.fsti(202,37-203,49)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_a2956f6222d1cd552e85c7df67ba2e4b @u0 @x1 @x2)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_a2956f6222d1cd552e85c7df67ba2e4b @u0 @x1 @x2))
    :qid typing_Tm_abs_a2956f6222d1cd552e85c7df67ba2e4b))
  :named typing_Tm_abs_a2956f6222d1cd552e85c7df67ba2e4b))
; typing_Tm_abs_a29c14cc8769b5fc8264273c81750697
;;; Fact-ids: Name FStar.Sequence.Base.build_contains_equiv_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(274,24-275,56); use=FStar.Sequence.Base.fsti(274,24-275,56)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_a29c14cc8769b5fc8264273c81750697 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_a29c14cc8769b5fc8264273c81750697 @u0))
    :qid typing_Tm_abs_a29c14cc8769b5fc8264273c81750697))
  :named typing_Tm_abs_a29c14cc8769b5fc8264273c81750697))
; typing_Tm_abs_a33febf114cfaf3ad847528c12555a33
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(463,53-465,37); use=FStar.Sequence.Base.fsti(463,53-465,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a33febf114cfaf3ad847528c12555a33 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a33febf114cfaf3ad847528c12555a33 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_a33febf114cfaf3ad847528c12555a33))
  :named typing_Tm_abs_a33febf114cfaf3ad847528c12555a33))
; typing_Tm_abs_a5a5595c8a20ba0bc0036f82e0d5ba1b
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(286,60-288,82); use=FStar.Sequence.Base.fsti(286,60-288,82)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_a5a5595c8a20ba0bc0036f82e0d5ba1b @u0 @x1 @x2)
     (Tm_arrow_02fee3dbfef7fc557baf388528a92704 @u0 @x1 @x2))
    :pattern ((Tm_abs_a5a5595c8a20ba0bc0036f82e0d5ba1b @u0 @x1 @x2))
    :qid typing_Tm_abs_a5a5595c8a20ba0bc0036f82e0d5ba1b))
  :named typing_Tm_abs_a5a5595c8a20ba0bc0036f82e0d5ba1b))
; typing_Tm_abs_a5e642002be72df1dc34d516e38cf44c
;;; Fact-ids: Name FStar.Sequence.Base.drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(500,36-501,56); use=FStar.Sequence.Base.fsti(500,36-501,56)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_a5e642002be72df1dc34d516e38cf44c @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_a5e642002be72df1dc34d516e38cf44c @u0 @x1))
    :qid typing_Tm_abs_a5e642002be72df1dc34d516e38cf44c))
  :named typing_Tm_abs_a5e642002be72df1dc34d516e38cf44c))
; typing_Tm_abs_a6dcd6e059edf66d2111e3d4d17f0b56
;;; Fact-ids: Name FStar.Sequence.Base.index_into_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(385,45-387,62); use=FStar.Sequence.Base.fsti(385,45-387,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_a6dcd6e059edf66d2111e3d4d17f0b56 @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_a6dcd6e059edf66d2111e3d4d17f0b56 @u0 @x1 @x2))
    :qid typing_Tm_abs_a6dcd6e059edf66d2111e3d4d17f0b56))
  :named typing_Tm_abs_a6dcd6e059edf66d2111e3d4d17f0b56))
; typing_Tm_abs_a710644814e219739b2e48a7dc52af1c
;;; Fact-ids: Name FStar.Sequence.Base.append_take_drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(528,45-529,80); use=FStar.Sequence.Base.fsti(528,45-529,80)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_a710644814e219739b2e48a7dc52af1c @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_a710644814e219739b2e48a7dc52af1c @u0 @x1 @x2))
    :qid typing_Tm_abs_a710644814e219739b2e48a7dc52af1c))
  :named typing_Tm_abs_a710644814e219739b2e48a7dc52af1c))
; typing_Tm_abs_a7151e66227271dd8bafe834a04e48a3
;;; Fact-ids: Name FStar.Sequence.Base.drop_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(463,53-465,37); use=FStar.Sequence.Base.fsti(463,53-465,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_a7151e66227271dd8bafe834a04e48a3 @x0 @u1 @x2 @x3 @x4)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_a7151e66227271dd8bafe834a04e48a3 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_a7151e66227271dd8bafe834a04e48a3))
  :named typing_Tm_abs_a7151e66227271dd8bafe834a04e48a3))
; typing_Tm_abs_a8f2386133b8a4d267ad299f11e2eff1
;;; Fact-ids: Name FStar.Sequence.Base.take_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(426,45-428,50); use=FStar.Sequence.Base.fsti(426,45-428,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_a8f2386133b8a4d267ad299f11e2eff1 @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_a8f2386133b8a4d267ad299f11e2eff1 @u0 @x1 @x2))
    :qid typing_Tm_abs_a8f2386133b8a4d267ad299f11e2eff1))
  :named typing_Tm_abs_a8f2386133b8a4d267ad299f11e2eff1))
; typing_Tm_abs_ad23239788dfa9c2d0ac96e4055e5ebb
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(231,59-232,36); use=FStar.Sequence.Base.fsti(231,59-232,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_ad23239788dfa9c2d0ac96e4055e5ebb @u0 @x1 @x2)
     (Tm_arrow_78db7a73878259478f25351c0588909c @u0 @x1 @x2))
    :pattern ((Tm_abs_ad23239788dfa9c2d0ac96e4055e5ebb @u0 @x1 @x2))
    :qid typing_Tm_abs_ad23239788dfa9c2d0ac96e4055e5ebb))
  :named typing_Tm_abs_ad23239788dfa9c2d0ac96e4055e5ebb))
; typing_Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(315,6-316,60); use=FStar.Sequence.Base.fsti(315,6-316,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4 @u0 @x1 @x2 @x3)
     (Tm_arrow_f5160ef1b10f61eb63515552a3aaf88c @u0 @x1 @x2 @x3))
    :pattern ((Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4))
  :named typing_Tm_abs_afc40fd0230e4a200ec1f1cbc1c509b4))
; typing_Tm_abs_aff2503f3f1830a0fe74775c7c9762e9
;;; Fact-ids: Name FStar.Sequence.Base.index_into_take_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(362,45-364,62); use=FStar.Sequence.Base.fsti(362,45-364,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_aff2503f3f1830a0fe74775c7c9762e9 @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_aff2503f3f1830a0fe74775c7c9762e9 @u0 @x1 @x2))
    :qid typing_Tm_abs_aff2503f3f1830a0fe74775c7c9762e9))
  :named typing_Tm_abs_aff2503f3f1830a0fe74775c7c9762e9))
; typing_Tm_abs_b365421ac8f75adba6fb2bdaadd991c0
;;; Fact-ids: Name FStar.Sequence.Base.singleton_length_one_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(172,24-172,88); use=FStar.Sequence.Base.fsti(172,24-172,88)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_b365421ac8f75adba6fb2bdaadd991c0 @x0 @u1)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_b365421ac8f75adba6fb2bdaadd991c0 @x0 @u1))
    :qid typing_Tm_abs_b365421ac8f75adba6fb2bdaadd991c0))
  :named typing_Tm_abs_b365421ac8f75adba6fb2bdaadd991c0))
; typing_Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c
;;; Fact-ids: Name FStar.Sequence.Base.take_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(546,24-547,31); use=FStar.Sequence.Base.fsti(546,24-547,31)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c @u0))
    :qid typing_Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c))
  :named typing_Tm_abs_b48b5d935e10ec7930ec9f99f4e6c43c))
; typing_Tm_abs_b6ad043746e3284562da8f78a0dabfe2
;;; Fact-ids: Name FStar.Sequence.Base.drop_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(537,36-538,27); use=FStar.Sequence.Base.fsti(537,36-538,27)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_b6ad043746e3284562da8f78a0dabfe2 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_b6ad043746e3284562da8f78a0dabfe2 @u0 @x1))
    :qid typing_Tm_abs_b6ad043746e3284562da8f78a0dabfe2))
  :named typing_Tm_abs_b6ad043746e3284562da8f78a0dabfe2))
; typing_Tm_abs_b98ffc521d5e3891c5620ece7724af20
;;; Fact-ids: Name FStar.Sequence.Base.is_prefix_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(337,37-341,52); use=FStar.Sequence.Base.fsti(337,37-341,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_b98ffc521d5e3891c5620ece7724af20 @u0 @x1 @x2)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_b98ffc521d5e3891c5620ece7724af20 @u0 @x1 @x2))
    :qid typing_Tm_abs_b98ffc521d5e3891c5620ece7724af20))
  :named typing_Tm_abs_b98ffc521d5e3891c5620ece7724af20))
; typing_Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee
;;; Fact-ids: Name FStar.Sequence.Base.drop_zero_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(537,24-538,27); use=FStar.Sequence.Base.fsti(537,24-538,27)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee @u0))
    :qid typing_Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee))
  :named typing_Tm_abs_ba70ae5c7ed19bad45252f077d52e9ee))
; typing_Tm_abs_bb55345ae9f4b3b6d8e1d2899ea4a492
;;; Fact-ids: Name FStar.Sequence.Base.drop_then_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(556,36-557,61); use=FStar.Sequence.Base.fsti(556,36-557,61)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_bb55345ae9f4b3b6d8e1d2899ea4a492 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_bb55345ae9f4b3b6d8e1d2899ea4a492 @u0 @x1))
    :qid typing_Tm_abs_bb55345ae9f4b3b6d8e1d2899ea4a492))
  :named typing_Tm_abs_bb55345ae9f4b3b6d8e1d2899ea4a492))
; typing_Tm_abs_bd076f603bdbc752dd7141c3c98628d6
;;; Fact-ids: Name FStar.Sequence.Base.take_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(513,24-514,50); use=FStar.Sequence.Base.fsti(513,24-514,50)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_bd076f603bdbc752dd7141c3c98628d6 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_bd076f603bdbc752dd7141c3c98628d6 @u0))
    :qid typing_Tm_abs_bd076f603bdbc752dd7141c3c98628d6))
  :named typing_Tm_abs_bd076f603bdbc752dd7141c3c98628d6))
; typing_Tm_abs_bd4c70377a2e59797e271c793ecd7b5f
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(312,37-316,60); use=FStar.Sequence.Base.fsti(312,37-316,60)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_bd4c70377a2e59797e271c793ecd7b5f @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_bd4c70377a2e59797e271c793ecd7b5f @u0 @x1))
    :qid typing_Tm_abs_bd4c70377a2e59797e271c793ecd7b5f))
  :named typing_Tm_abs_bd4c70377a2e59797e271c793ecd7b5f))
; typing_Tm_abs_c0cba7049519767a6ec86ec02f484121
;;; Fact-ids: Name FStar.Sequence.Base.index_into_singleton_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(210,24-211,31); use=FStar.Sequence.Base.fsti(210,24-211,31)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_c0cba7049519767a6ec86ec02f484121 @x0 @u1)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_c0cba7049519767a6ec86ec02f484121 @x0 @u1))
    :qid typing_Tm_abs_c0cba7049519767a6ec86ec02f484121))
  :named typing_Tm_abs_c0cba7049519767a6ec86ec02f484121))
; typing_Tm_abs_c114f2f2f32cfb6201d399c955a2f6fe
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,67-246,59); use=FStar.Sequence.Base.fsti(242,67-246,59)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_c114f2f2f32cfb6201d399c955a2f6fe @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_af8958e51b2f2b506113cd526fbdb451 @u0 @x1 @x2 @x3 @x4))
    :pattern ((Tm_abs_c114f2f2f32cfb6201d399c955a2f6fe @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_c114f2f2f32cfb6201d399c955a2f6fe))
  :named typing_Tm_abs_c114f2f2f32cfb6201d399c955a2f6fe))
; typing_Tm_abs_c1e53a2c41a859287b57cbda24e18e37
;;; Fact-ids: Name FStar.Sequence.Base.element_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(490,24-491,47); use=FStar.Sequence.Base.fsti(490,24-491,47)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_c1e53a2c41a859287b57cbda24e18e37 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_c1e53a2c41a859287b57cbda24e18e37 @u0))
    :qid typing_Tm_abs_c1e53a2c41a859287b57cbda24e18e37))
  :named typing_Tm_abs_c1e53a2c41a859287b57cbda24e18e37))
; typing_Tm_abs_c217b8f10ad798870898534d567c4f97
;;; Fact-ids: Name FStar.Sequence.Base.take_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(349,36-350,43); use=FStar.Sequence.Base.fsti(349,36-350,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_c217b8f10ad798870898534d567c4f97 @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_c217b8f10ad798870898534d567c4f97 @u0 @x1 @x2))
    :qid typing_Tm_abs_c217b8f10ad798870898534d567c4f97))
  :named typing_Tm_abs_c217b8f10ad798870898534d567c4f97))
; typing_Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a
;;; Fact-ids: Name FStar.Sequence.Base.take_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(288,4-288,82); use=FStar.Sequence.Base.fsti(288,4-288,82)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a @x0 @u1 @x2 @x3 @x4)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a))
  :named typing_Tm_abs_c5ba3c02b2e7e37f882e7c2936ef3f0a))
; typing_Tm_abs_c84e5cc8abb5d1d4e77c86591dfe8a4c
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(475,44-476,62); use=FStar.Sequence.Base.fsti(475,44-476,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_c84e5cc8abb5d1d4e77c86591dfe8a4c @u0 @x1 @x2 @x3)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_c84e5cc8abb5d1d4e77c86591dfe8a4c @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_c84e5cc8abb5d1d4e77c86591dfe8a4c))
  :named typing_Tm_abs_c84e5cc8abb5d1d4e77c86591dfe8a4c))
; typing_Tm_abs_cd0a6c034c477e0204c9914ff3e2142e
;;; Fact-ids: Name FStar.Sequence.Base.drop_commutes_with_in_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(450,45-452,56); use=FStar.Sequence.Base.fsti(450,45-452,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_cd0a6c034c477e0204c9914ff3e2142e @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_cd0a6c034c477e0204c9914ff3e2142e @u0 @x1 @x2))
    :qid typing_Tm_abs_cd0a6c034c477e0204c9914ff3e2142e))
  :named typing_Tm_abs_cd0a6c034c477e0204c9914ff3e2142e))
; typing_Tm_abs_d0f10085d08445dbfe5ffedb31b98f42
;;; Fact-ids: Name FStar.Sequence.Base.take_ignores_out_of_range_update_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(437,24-439,37); use=FStar.Sequence.Base.fsti(437,24-439,37)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_d0f10085d08445dbfe5ffedb31b98f42 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_d0f10085d08445dbfe5ffedb31b98f42 @u0))
    :qid typing_Tm_abs_d0f10085d08445dbfe5ffedb31b98f42))
  :named typing_Tm_abs_d0f10085d08445dbfe5ffedb31b98f42))
; typing_Tm_abs_d22878a91510741da92072afcad2619b
;;; Fact-ids: Name FStar.Sequence.Base.index_into_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(385,36-387,62); use=FStar.Sequence.Base.fsti(385,36-387,62)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_d22878a91510741da92072afcad2619b @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_d22878a91510741da92072afcad2619b @u0 @x1))
    :qid typing_Tm_abs_d22878a91510741da92072afcad2619b))
  :named typing_Tm_abs_d22878a91510741da92072afcad2619b))
; typing_Tm_abs_d498c597f803acdee7a21fc346f300cf
;;; Fact-ids: Name FStar.Sequence.Base.append_then_take_or_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(413,48-415,73); use=FStar.Sequence.Base.fsti(413,48-415,73)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d498c597f803acdee7a21fc346f300cf @u0 @x1 @x2 @x3)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_d498c597f803acdee7a21fc346f300cf @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_d498c597f803acdee7a21fc346f300cf))
  :named typing_Tm_abs_d498c597f803acdee7a21fc346f300cf))
; typing_Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea
;;; Fact-ids: Name FStar.Sequence.Base.index_into_singleton_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(210,24-211,31); use=FStar.Sequence.Base.fsti(210,24-211,31)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea @u0))
    :qid typing_Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea))
  :named typing_Tm_abs_d6139d0112cea9f7a15b3aa55bbd82ea))
; typing_Tm_abs_d73f1cd6462221ff682dd00327afd6b2
;;; Fact-ids: Name FStar.Sequence.Base.index_into_build_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(191,44-194,59); use=FStar.Sequence.Base.fsti(191,44-194,59)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_d73f1cd6462221ff682dd00327afd6b2 @u0 @x1 @x2 @x3)
     (Tm_arrow_b9f150a8197c4d7cba8da04e80ae965a @u0 @x1 @x2 @x3))
    :pattern ((Tm_abs_d73f1cd6462221ff682dd00327afd6b2 @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_d73f1cd6462221ff682dd00327afd6b2))
  :named typing_Tm_abs_d73f1cd6462221ff682dd00327afd6b2))
; typing_Tm_abs_d92f5ae918ff8257c4ef99a370103dd6
;;; Fact-ids: Name FStar.Sequence.Base.extensionality_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(324,24-325,24); use=FStar.Sequence.Base.fsti(324,24-325,24)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_d92f5ae918ff8257c4ef99a370103dd6 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_d92f5ae918ff8257c4ef99a370103dd6 @u0))
    :qid typing_Tm_abs_d92f5ae918ff8257c4ef99a370103dd6))
  :named typing_Tm_abs_d92f5ae918ff8257c4ef99a370103dd6))
; typing_Tm_abs_dafdd1e772dbd3045ee9b2be1b5978d1
;;; Fact-ids: Name FStar.Sequence.Base.index_into_take_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(362,36-364,62); use=FStar.Sequence.Base.fsti(362,36-364,62)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_dafdd1e772dbd3045ee9b2be1b5978d1 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_dafdd1e772dbd3045ee9b2be1b5978d1 @u0 @x1))
    :qid typing_Tm_abs_dafdd1e772dbd3045ee9b2be1b5978d1))
  :named typing_Tm_abs_dafdd1e772dbd3045ee9b2be1b5978d1))
; typing_Tm_abs_de12274bef9bca92fc298854919d6033
;;; Fact-ids: Name FStar.Sequence.Base.element_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(490,36-491,47); use=FStar.Sequence.Base.fsti(490,36-491,47)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_de12274bef9bca92fc298854919d6033 @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_de12274bef9bca92fc298854919d6033 @u0 @x1))
    :qid typing_Tm_abs_de12274bef9bca92fc298854919d6033))
  :named typing_Tm_abs_de12274bef9bca92fc298854919d6033))
; typing_Tm_abs_de8bc80a281335391bd3fab6d1ea8fa2
;;; Fact-ids: Name FStar.Sequence.Base.extensionality_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(324,36-325,24); use=FStar.Sequence.Base.fsti(324,36-325,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_de8bc80a281335391bd3fab6d1ea8fa2 @u0 @x1 @x2)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_de8bc80a281335391bd3fab6d1ea8fa2 @u0 @x1 @x2))
    :qid typing_Tm_abs_de8bc80a281335391bd3fab6d1ea8fa2))
  :named typing_Tm_abs_de8bc80a281335391bd3fab6d1ea8fa2))
; typing_Tm_abs_e11cb38afa46b88ced180231820f25f0
;;; Fact-ids: Name FStar.Sequence.Base.build_increments_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(181,36-182,37); use=FStar.Sequence.Base.fsti(181,36-182,37)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_e11cb38afa46b88ced180231820f25f0 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_e11cb38afa46b88ced180231820f25f0 @x0 @u1 @x2))
    :qid typing_Tm_abs_e11cb38afa46b88ced180231820f25f0))
  :named typing_Tm_abs_e11cb38afa46b88ced180231820f25f0))
; typing_Tm_abs_e396a48c039bce289ea22703129920ea
;;; Fact-ids: Name FStar.Sequence.Base.update_maintains_length_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(231,36-232,36); use=FStar.Sequence.Base.fsti(231,36-232,36)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType
     (Tm_abs_e396a48c039bce289ea22703129920ea @u0 @x1)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_e396a48c039bce289ea22703129920ea @u0 @x1))
    :qid typing_Tm_abs_e396a48c039bce289ea22703129920ea))
  :named typing_Tm_abs_e396a48c039bce289ea22703129920ea))
; typing_Tm_abs_e67749f29f6687f5dd07bc5e74b5fffe
;;; Fact-ids: Name FStar.Sequence.Base.update_then_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(242,59-246,59); use=FStar.Sequence.Base.fsti(242,59-246,59)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_e67749f29f6687f5dd07bc5e74b5fffe @u0 @x1 @x2)
     (Tm_arrow_78db7a73878259478f25351c0588909c @u0 @x1 @x2))
    :pattern ((Tm_abs_e67749f29f6687f5dd07bc5e74b5fffe @u0 @x1 @x2))
    :qid typing_Tm_abs_e67749f29f6687f5dd07bc5e74b5fffe))
  :named typing_Tm_abs_e67749f29f6687f5dd07bc5e74b5fffe))
; typing_Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(256,22-256,91); use=FStar.Sequence.Base.fsti(256,22-256,91)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d @u0 @x1 @x2 @x3)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d))
  :named typing_Tm_abs_e8264bbbce1c03d1cdf2923457d90c8d))
; typing_Tm_abs_ec0a291bfe14c019921de1fd4fe0cb8d
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(255,36-256,91); use=FStar.Sequence.Base.fsti(255,36-256,91)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_ec0a291bfe14c019921de1fd4fe0cb8d @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_ec0a291bfe14c019921de1fd4fe0cb8d @x0 @u1 @x2))
    :qid typing_Tm_abs_ec0a291bfe14c019921de1fd4fe0cb8d))
  :named typing_Tm_abs_ec0a291bfe14c019921de1fd4fe0cb8d))
; typing_Tm_abs_f44affb4b17b0be7dc6eba354f798d4c
;;; Fact-ids: Name FStar.Sequence.Base.contains_iff_exists_index_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(255,24-256,91); use=FStar.Sequence.Base.fsti(255,24-256,91)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_f44affb4b17b0be7dc6eba354f798d4c @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_f44affb4b17b0be7dc6eba354f798d4c @u0))
    :qid typing_Tm_abs_f44affb4b17b0be7dc6eba354f798d4c))
  :named typing_Tm_abs_f44affb4b17b0be7dc6eba354f798d4c))
; typing_Tm_abs_fa388bd14d1f37066c80a0239ba94b12
;;; Fact-ids: Name FStar.Sequence.Base.append_then_take_or_drop_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(413,24-415,73); use=FStar.Sequence.Base.fsti(413,24-415,73)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_abs_fa388bd14d1f37066c80a0239ba94b12 @u0)
     (Tm_arrow_4ee6f96398a3f4e5da4065536e4e3d0a @u0))
    :pattern ((Tm_abs_fa388bd14d1f37066c80a0239ba94b12 @u0))
    :qid typing_Tm_abs_fa388bd14d1f37066c80a0239ba94b12))
  :named typing_Tm_abs_fa388bd14d1f37066c80a0239ba94b12))
; typing_Tm_abs_faebc5593fb1c46f4d9612d8ea592369
;;; Fact-ids: Name FStar.Sequence.Base.drop_ranks_less_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(500,36-501,56); use=FStar.Sequence.Base.fsti(500,36-501,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_faebc5593fb1c46f4d9612d8ea592369 @u0 @x1 @x2)
     Tm_arrow_1742ee5bbc9c9e74913cc041d85062b6)
    :pattern ((Tm_abs_faebc5593fb1c46f4d9612d8ea592369 @u0 @x1 @x2))
    :qid typing_Tm_abs_faebc5593fb1c46f4d9612d8ea592369))
  :named typing_Tm_abs_faebc5593fb1c46f4d9612d8ea592369))
; typing_Tm_abs_fdfdaa4d1129c117bdc941c29a8ffcf1
;;; Fact-ids: Name FStar.Sequence.Base.rank_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(481,24-481,61); use=FStar.Sequence.Base.fsti(481,24-481,61)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_abs_fdfdaa4d1129c117bdc941c29a8ffcf1 @x0 @u1)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_fdfdaa4d1129c117bdc941c29a8ffcf1 @x0 @u1))
    :qid typing_Tm_abs_fdfdaa4d1129c117bdc941c29a8ffcf1))
  :named typing_Tm_abs_fdfdaa4d1129c117bdc941c29a8ffcf1))
; typing_Tm_abs_fe6e2d90dbe9654ec9c9320dcd50c702
;;; Fact-ids: Name FStar.Sequence.Base.drop_contains_equiv_exists_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(299,60-301,83); use=FStar.Sequence.Base.fsti(299,60-301,83)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_fe6e2d90dbe9654ec9c9320dcd50c702 @u0 @x1 @x2)
     (Tm_arrow_02fee3dbfef7fc557baf388528a92704 @u0 @x1 @x2))
    :pattern ((Tm_abs_fe6e2d90dbe9654ec9c9320dcd50c702 @u0 @x1 @x2))
    :qid typing_Tm_abs_fe6e2d90dbe9654ec9c9320dcd50c702))
  :named typing_Tm_abs_fe6e2d90dbe9654ec9c9320dcd50c702))
; typing_Tm_abs_ff275cefdc7be6ac33ed76e6f974d79a
;;; Fact-ids: Name FStar.Sequence.Base.equal_def_fact; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(312,37-316,60); use=FStar.Sequence.Base.fsti(312,37-316,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_abs_ff275cefdc7be6ac33ed76e6f974d79a @u0 @x1 @x2)
     (Tm_arrow_e5823aae16550686cee617452906b4b6 @u0 @x1))
    :pattern ((Tm_abs_ff275cefdc7be6ac33ed76e6f974d79a @u0 @x1 @x2))
    :qid typing_Tm_abs_ff275cefdc7be6ac33ed76e6f974d79a))
  :named typing_Tm_abs_ff275cefdc7be6ac33ed76e6f974d79a))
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
(declare-fun uu___22 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (s0: FStar.Sequence.Base.seq a)
;   (s1: FStar.Sequence.Base.seq a)
;   (f: FStar.Sequence.Permutation.index_fun s0).
;   (* - Could not prove post-condition *)
;   (FStar.Sequence.Base.length s0 == FStar.Sequence.Base.length s1 ==>
;     (forall (x: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)).
;         (* - Could not prove post-condition *)
;         forall (y: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)).
;           Prims.hasEq (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)) /\
;           (x <> y ==>
;             Prims.hasEq (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0))))) /\
;   (FStar.Sequence.Base.length s0 == FStar.Sequence.Base.length s1 /\
;     (forall (x: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0))
;         (y: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)).
;         x <> y ==> f x <> f y) ==>
;     (forall (i: Prims.nat{i < FStar.Sequence.Base.length s0}).
;         (* - Subtyping check failed\n  - Expected type i: Prims.nat{i < FStar.Sequence.Base.length s1}\n    got type nat_at_most (FStar.Sequence.Base.length s0) *)
;         f i < FStar.Sequence.Base.length s0 ==> f i < FStar.Sequence.Base.length s1))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_permutation’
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
       (HasType @x0 (Tm_type uu___22))
       (HasType @x1 (FStar.Sequence.Base.seq uu___22 @x0))
       (HasType @x2 (FStar.Sequence.Base.seq uu___22 @x0))
       (HasType @x3 (FStar.Sequence.Permutation.index_fun uu___22 @x0 @x1)))
      ;; def=FStar.Sequence.Permutation.fst(27,2-31,39); use=FStar.Sequence.Permutation.fst(27,2-31,39)
      (and
       (implies
        ;; def=FStar.Sequence.Permutation.fst(27,2-27,28); use=FStar.Sequence.Permutation.fst(27,2-27,28)
        (= (FStar.Sequence.Base.length uu___22 @x0 @x1) (FStar.Sequence.Base.length uu___22 @x0 @x2))
        ;; def=FStar.Sequence.Permutation.fst(27,2-29,24); use=FStar.Sequence.Permutation.fst(27,2-29,24)
        (forall ((@x4 Term))
         (! (implies
           (HasType
            @x4
            (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length uu___22 @x0 @x1)))
           ;; def=FStar.Sequence.Permutation.fst(28,12-29,23); use=FStar.Sequence.Permutation.fst(28,12-29,23)
           (forall ((@x5 Term))
            (! (implies
              (HasType
               @x5
               (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length uu___22 @x0 @x1)))
              ;; def=FStar.Sequence.Permutation.fsti(40,29-40,81); use=FStar.Sequence.Permutation.fst(28,12-29,23)
              (and
               ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fst(29,7-29,8)
               (or
                label_1
                ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fst(29,7-29,8)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fst(29,7-29,8)
                 (Prims.hasEq
                  U_zero
                  (FStar.Sequence.Permutation.nat_at_most
                   (FStar.Sequence.Base.length uu___22 @x0 @x1)))))
               (implies
                ;; def=FStar.Sequence.Permutation.fst(29,2-29,8); use=FStar.Sequence.Permutation.fst(29,2-29,8)
                (not (= @x4 @x5))
                ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fsti(40,57-40,81)
                (or
                 label_2
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fst(29,2-29,23)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fst(29,2-29,23)
                  (Prims.hasEq
                   U_zero
                   (FStar.Sequence.Permutation.nat_at_most
                    (FStar.Sequence.Base.length uu___22 @x0 @x1))))))))
             :qid @query.2)))
          :qid @query.1)))
       (implies
        ;; def=FStar.Sequence.Permutation.fst(27,2-29,24); use=FStar.Sequence.Permutation.fst(27,2-29,24)
        (and
         ;; def=FStar.Sequence.Permutation.fst(27,2-27,28); use=FStar.Sequence.Permutation.fst(27,2-27,28)
         (=
          (FStar.Sequence.Base.length uu___22 @x0 @x1)
          (FStar.Sequence.Base.length uu___22 @x0 @x2))
         ;; def=FStar.Sequence.Permutation.fst(28,2-29,24); use=FStar.Sequence.Permutation.fst(28,2-29,24)
         (forall ((@x4 Term) (@x5 Term))
          (! (implies
            (and
             (HasType
              @x4
              (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length uu___22 @x0 @x1)))
             (HasType
              @x5
              (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length uu___22 @x0 @x1)))
             ;; def=FStar.Sequence.Permutation.fst(29,2-29,8); use=FStar.Sequence.Permutation.fst(29,2-29,8)
             (not (= @x4 @x5)))
            ;; def=FStar.Sequence.Permutation.fst(29,13-29,23); use=FStar.Sequence.Permutation.fst(29,13-29,23)
            (not (= (ApplyTT @x3 @x4) (ApplyTT @x3 @x5))))
           :qid @query.3)))
        ;; def=FStar.Sequence.Permutation.fst(27,2-31,39); use=FStar.Sequence.Permutation.fst(27,2-31,39)
        (forall ((@x4 Term))
         (! (implies
           (and
            (HasType @x4 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 uu___22 @x0 @x1))
            ;; def=FStar.Sequence.Permutation.fsti(37,34-37,39); use=FStar.Sequence.Permutation.fst(31,33-31,38)
            (<
             (BoxInt_proj_0 (ApplyTT @x3 @x4))
             (BoxInt_proj_0 (FStar.Sequence.Base.length uu___22 @x0 @x1))))
           ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fst(31,33-31,38)
           (or
            label_3
            ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fst(31,33-31,38)
            (<
             (BoxInt_proj_0 (ApplyTT @x3 @x4))
             (BoxInt_proj_0 (FStar.Sequence.Base.length uu___22 @x0 @x2)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Sequence.Permutation.is_permutation, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___186 () Universe)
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
 (! ;; def=FStar.Sequence.Permutation.fsti(47,4-55,48); use=FStar.Sequence.Permutation.fsti(47,4-47,9)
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
;   (s0: FStar.Sequence.Base.seq a)
;   (s1: FStar.Sequence.Base.seq a)
;   (f: FStar.Sequence.Permutation.index_fun s0)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (FStar.Sequence.Base.length s0 == FStar.Sequence.Base.length s1 ==>
;     (forall (x: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)).
;         (* - Could not prove post-condition *)
;         forall (y: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)).
;           Prims.hasEq (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)) /\
;           (x <> y ==>
;             Prims.hasEq (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0))))) /\
;   (FStar.Sequence.Base.length s0 == FStar.Sequence.Base.length s1 /\
;     (forall (x: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0))
;         (y: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)).
;         {:pattern f x; f y}
;         x <> y ==> f x <> f y) ==>
;     (forall (i: Prims.nat{i < FStar.Sequence.Base.length s0}).
;         (* - Subtyping check failed\n  - Expected type i: Prims.nat{i < FStar.Sequence.Base.length s1}\n    got type nat_at_most (FStar.Sequence.Base.length s0) *)
;         f i < FStar.Sequence.Base.length s0 ==> f i < FStar.Sequence.Base.length s1))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.Sequence.Permutation.reveal_is_permutation’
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
   ;; def=FStar.Sequence.Permutation.fsti(46,0-55,48); use=FStar.Sequence.Permutation.fsti(46,0-55,48)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___186))
       (HasType @x1 (FStar.Sequence.Base.seq uu___186 @x0))
       (HasType @x2 (FStar.Sequence.Base.seq uu___186 @x0))
       (HasType @x3 (FStar.Sequence.Permutation.index_fun uu___186 @x0 @x1))
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=FStar.Sequence.Permutation.fsti(49,11-55,47); use=FStar.Sequence.Permutation.fsti(49,11-55,47)
      (and
       (implies
        ;; def=FStar.Sequence.Permutation.fsti(49,11-49,37); use=FStar.Sequence.Permutation.fsti(49,11-49,37)
        (=
         (FStar.Sequence.Base.length uu___186 @x0 @x1)
         (FStar.Sequence.Base.length uu___186 @x0 @x2))
        ;; def=FStar.Sequence.Permutation.fsti(49,11-52,35); use=FStar.Sequence.Permutation.fsti(49,11-52,35)
        (forall ((@x5 Term))
         (! (implies
           (HasType
            @x5
            (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length uu___186 @x0 @x1)))
           ;; def=FStar.Sequence.Permutation.fsti(51,21-52,34); use=FStar.Sequence.Permutation.fsti(51,21-52,34)
           (forall ((@x6 Term))
            (! (implies
              (HasType
               @x6
               (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length uu___186 @x0 @x1)))
              ;; def=FStar.Sequence.Permutation.fsti(40,29-52,19); use=FStar.Sequence.Permutation.fsti(51,21-52,34)
              (and
               ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fsti(52,18-52,19)
               (or
                label_1
                ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fsti(52,18-52,19)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fsti(52,18-52,19)
                 (Prims.hasEq
                  U_zero
                  (FStar.Sequence.Permutation.nat_at_most
                   (FStar.Sequence.Base.length uu___186 @x0 @x1)))))
               (implies
                ;; def=FStar.Sequence.Permutation.fsti(52,13-52,19); use=FStar.Sequence.Permutation.fsti(52,13-52,19)
                (not (= @x5 @x6))
                ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fsti(40,57-40,81)
                (or
                 label_2
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fsti(52,13-52,34)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fsti(52,13-52,34)
                  (Prims.hasEq
                   U_zero
                   (FStar.Sequence.Permutation.nat_at_most
                    (FStar.Sequence.Base.length uu___186 @x0 @x1))))))))
             :qid @query.2)))
          :qid @query.1)))
       (implies
        ;; def=FStar.Sequence.Permutation.fsti(49,11-52,35); use=FStar.Sequence.Permutation.fsti(49,11-52,35)
        (and
         ;; def=FStar.Sequence.Permutation.fsti(49,11-49,37); use=FStar.Sequence.Permutation.fsti(49,11-49,37)
         (=
          (FStar.Sequence.Base.length uu___186 @x0 @x1)
          (FStar.Sequence.Base.length uu___186 @x0 @x2))
         ;; def=FStar.Sequence.Permutation.fsti(51,11-52,35); use=FStar.Sequence.Permutation.fsti(51,11-52,35)
         (forall ((@x5 Term) (@x6 Term))
          (! (implies
            (and
             (HasType
              @x5
              (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length uu___186 @x0 @x1)))
             (HasType
              @x6
              (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length uu___186 @x0 @x1)))
             ;; def=FStar.Sequence.Permutation.fsti(52,13-52,19); use=FStar.Sequence.Permutation.fsti(52,13-52,19)
             (not (= @x5 @x6)))
            ;; def=FStar.Sequence.Permutation.fsti(52,24-52,34); use=FStar.Sequence.Permutation.fsti(52,24-52,34)
            (not (= (ApplyTT @x3 @x5) (ApplyTT @x3 @x6))))
           :pattern ((ApplyTT @x3 @x5) (ApplyTT @x3 @x6))
           :qid @query.3)))
        ;; def=FStar.Sequence.Permutation.fsti(49,11-55,47); use=FStar.Sequence.Permutation.fsti(49,11-55,47)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 uu___186 @x0 @x1))
            ;; def=FStar.Sequence.Permutation.fsti(37,34-37,39); use=FStar.Sequence.Permutation.fsti(55,41-55,46)
            (<
             (BoxInt_proj_0 (ApplyTT @x3 @x5))
             (BoxInt_proj_0 (FStar.Sequence.Base.length uu___186 @x0 @x1))))
           ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fsti(55,41-55,46)
           (or
            label_3
            ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fsti(55,41-55,46)
            (<
             (BoxInt_proj_0 (ApplyTT @x3 @x5))
             (BoxInt_proj_0 (FStar.Sequence.Base.length uu___186 @x0 @x2)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Sequence.Permutation.reveal_is_permutation, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Sequence.Permutation.is_permutation (Universe Term Term Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
;;; Fact-ids: Name FStar.Sequence.Permutation.is_permutation; Namespace FStar.Sequence.Permutation
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(26,4-26,18); use=FStar.Sequence.Permutation.fst(26,4-26,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Sequence.Base.seq @u0 @x1))
      (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1))
      (HasType @x4 (FStar.Sequence.Permutation.index_fun @u0 @x1 @x2)))
     (HasType (FStar.Sequence.Permutation.is_permutation @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((FStar.Sequence.Permutation.is_permutation @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.Sequence.Permutation.is_permutation))
  :named typing_FStar.Sequence.Permutation.is_permutation))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___186 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; y: FStar.Sequence.Permutation.nat_at_most (S.length s0) -> Prims.GTot prop
(declare-fun Tm_arrow_1cc69610017ed9fc51f428cccb6d6126 (Universe Term Term) Term)
; kinding_Tm_arrow_1cc69610017ed9fc51f428cccb6d6126
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fsti(40,29-40,53); use=FStar.Sequence.Permutation.fst(28,12-28,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_1cc69610017ed9fc51f428cccb6d6126 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_1cc69610017ed9fc51f428cccb6d6126 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_1cc69610017ed9fc51f428cccb6d6126))
  :named kinding_Tm_arrow_1cc69610017ed9fc51f428cccb6d6126))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fsti(40,29-40,53); use=FStar.Sequence.Permutation.fst(28,12-28,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1cc69610017ed9fc51f428cccb6d6126 @u2 @x3 @x4))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1cc69610017ed9fc51f428cccb6d6126 @u2 @x3 @x4)))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_1cc69610017ed9fc51f428cccb6d6126))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_1cc69610017ed9fc51f428cccb6d6126))
; interpretation_Tm_arrow_1cc69610017ed9fc51f428cccb6d6126
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fsti(40,29-40,53); use=FStar.Sequence.Permutation.fst(28,12-28,13)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1cc69610017ed9fc51f428cccb6d6126 @u1 @x2 @x3))
     (and
      ;; def=FStar.Sequence.Permutation.fsti(40,29-40,53); use=FStar.Sequence.Permutation.fst(28,12-28,13)
      (forall ((@x4 Term))
       (! (implies
         (HasType
          @x4
          (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length @u1 @x2 @x3)))
         (HasType (ApplyTT @x0 @x4) Prims.prop))
        :pattern ((ApplyTT @x0 @x4))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_1cc69610017ed9fc51f428cccb6d6126.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1cc69610017ed9fc51f428cccb6d6126 @u1 @x2 @x3)))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_1cc69610017ed9fc51f428cccb6d6126))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_1cc69610017ed9fc51f428cccb6d6126))
(declare-fun Tm_abs_2317213273777086734b5267b067371a (Universe Term Term Term Term) Term)
; typing_Tm_abs_2317213273777086734b5267b067371a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(28,12-29,23); use=FStar.Sequence.Permutation.fst(28,12-29,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_2317213273777086734b5267b067371a @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_1cc69610017ed9fc51f428cccb6d6126 @u0 @x1 @x2))
    :pattern ((Tm_abs_2317213273777086734b5267b067371a @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_2317213273777086734b5267b067371a))
  :named typing_Tm_abs_2317213273777086734b5267b067371a))
; interpretation_Tm_abs_2317213273777086734b5267b067371a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(28,12-29,23); use=FStar.Sequence.Permutation.fst(28,12-29,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_2317213273777086734b5267b067371a @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.l_imp
      (Prims.b2t
       (Prims.op_disEquality
        (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length @u1 @x2 @x3))
        @x4
        @x0))
      (Prims.b2t
       (Prims.op_disEquality
        (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length @u1 @x2 @x3))
        (ApplyTT @x5 @x4)
        (ApplyTT @x5 @x0)))))
    :pattern ((ApplyTT (Tm_abs_2317213273777086734b5267b067371a @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_2317213273777086734b5267b067371a))
  :named interpretation_Tm_abs_2317213273777086734b5267b067371a))

(declare-fun Tm_abs_0098daa0964fb4af43bf99ee100ca4ee (Universe Term Term Term) Term)
; typing_Tm_abs_0098daa0964fb4af43bf99ee100ca4ee
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(28,12-29,23); use=FStar.Sequence.Permutation.fst(28,12-29,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_0098daa0964fb4af43bf99ee100ca4ee @u0 @x1 @x2 @x3)
     (Tm_arrow_1cc69610017ed9fc51f428cccb6d6126 @u0 @x1 @x2))
    :pattern ((Tm_abs_0098daa0964fb4af43bf99ee100ca4ee @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_0098daa0964fb4af43bf99ee100ca4ee))
  :named typing_Tm_abs_0098daa0964fb4af43bf99ee100ca4ee))
; interpretation_Tm_abs_0098daa0964fb4af43bf99ee100ca4ee
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(28,12-29,23); use=FStar.Sequence.Permutation.fst(28,12-29,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_0098daa0964fb4af43bf99ee100ca4ee @u1 @x2 @x3 @x4) @x0)
     (Prims.l_Forall
      U_zero
      (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length @u1 @x2 @x3))
      (Tm_abs_2317213273777086734b5267b067371a @u1 @x2 @x3 @x0 @x4)))
    :pattern ((ApplyTT (Tm_abs_0098daa0964fb4af43bf99ee100ca4ee @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_0098daa0964fb4af43bf99ee100ca4ee))
  :named interpretation_Tm_abs_0098daa0964fb4af43bf99ee100ca4ee))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(28,2-29,24); use=FStar.Sequence.Permutation.fst(28,2-29,24)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length @u0 @x1 @x2))
       (Tm_abs_0098daa0964fb4af43bf99ee100ca4ee @u0 @x1 @x2 @x3)))
     ;; def=FStar.Sequence.Permutation.fst(28,2-29,24); use=FStar.Sequence.Permutation.fst(28,2-29,24)
     (forall ((@x4 Term) (@x5 Term))
      (! (implies
        (and
         (HasType
          @x4
          (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length @u0 @x1 @x2)))
         (HasType
          @x5
          (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length @u0 @x1 @x2)))
         ;; def=FStar.Sequence.Permutation.fst(29,2-29,8); use=FStar.Sequence.Permutation.fst(29,2-29,8)
         (not (= @x4 @x5)))
        ;; def=FStar.Sequence.Permutation.fst(29,13-29,23); use=FStar.Sequence.Permutation.fst(29,13-29,23)
        (not (= (ApplyTT @x3 @x4) (ApplyTT @x3 @x5))))
       :qid l_quant_interp_f7d9ac3bf8bb64afeed759e66aab3bc6.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length @u0 @x1 @x2))
        (Tm_abs_0098daa0964fb4af43bf99ee100ca4ee @u0 @x1 @x2 @x3))))
    :qid l_quant_interp_f7d9ac3bf8bb64afeed759e66aab3bc6))
  :named l_quant_interp_f7d9ac3bf8bb64afeed759e66aab3bc6))




(declare-fun Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef (Universe Term Term Term Term) Term)
; typing_Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(30,2-31,39); use=FStar.Sequence.Permutation.fst(30,2-31,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_78db7a73878259478f25351c0588909c @u0 @x1 @x2))
    :pattern ((Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef))
  :named typing_Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef))
; interpretation_Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(30,2-31,39); use=FStar.Sequence.Permutation.fst(30,2-31,39)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef @u1 @x2 @x3 @x4 @x5) @x0)
     (Prims.eq2
      @u1
      @x2
      (FStar.Sequence.Base.index @u1 @x2 @x3 @x0)
      (FStar.Sequence.Base.index @u1 @x2 @x4 (ApplyTT @x5 @x0))))
    :pattern ((ApplyTT (Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef))
  :named interpretation_Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef))

; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(30,2-31,39); use=FStar.Sequence.Permutation.fst(30,2-31,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.l_Forall
       U_zero
       (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u0 @x1 @x2)
       (Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef @u0 @x1 @x2 @x3 @x4)))
     ;; def=FStar.Sequence.Permutation.fst(30,2-31,39); use=FStar.Sequence.Permutation.fst(30,2-31,39)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u0 @x1 @x2))
        ;; def=FStar.Sequence.Permutation.fst(31,6-31,38); use=FStar.Sequence.Permutation.fst(31,6-31,38)
        (=
         (FStar.Sequence.Base.index @u0 @x1 @x2 @x5)
         (FStar.Sequence.Base.index @u0 @x1 @x3 (ApplyTT @x4 @x5))))
       :qid l_quant_interp_1af042027a90fc66cd811f4e1196c5be.1)))
    :pattern
     ((Valid
       (Prims.l_Forall
        U_zero
        (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u0 @x1 @x2)
        (Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef @u0 @x1 @x2 @x3 @x4))))
    :qid l_quant_interp_1af042027a90fc66cd811f4e1196c5be))
  :named l_quant_interp_1af042027a90fc66cd811f4e1196c5be))

; Encoding query formula : forall (a: Type)
;   (s0: FStar.Sequence.Base.seq a)
;   (s1: FStar.Sequence.Base.seq a)
;   (f: FStar.Sequence.Permutation.index_fun s0).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (FStar.Sequence.Permutation.is_permutation s0 s1 f <==>
;           FStar.Sequence.Base.length s0 == FStar.Sequence.Base.length s1 /\
;           (forall (x: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0))
;               (y: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)).
;               {:pattern f x; f y}
;               x <> y ==> f x <> f y) /\
;           (forall (i: Prims.nat{i < FStar.Sequence.Base.length s0}).
;               {:pattern FStar.Sequence.Base.index s1 (f i)}
;               FStar.Sequence.Base.index s0 i == FStar.Sequence.Base.index s1 (f i))) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (FStar.Sequence.Base.length s0 == FStar.Sequence.Base.length s1) /\
;         (forall (x: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0))
;             (y: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)).
;             x <> y ==> f x <> f y) /\
;         (forall (i: Prims.nat{i < FStar.Sequence.Base.length s0}).
;             FStar.Sequence.Base.index s0 i == FStar.Sequence.Base.index s1 (f i)) ==
;         FStar.Sequence.Permutation.is_permutation s0 s1 f ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal_is_permutation’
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
       (HasType @x0 (Tm_type uu___186))
       (HasType @x1 (FStar.Sequence.Base.seq uu___186 @x0))
       (HasType @x2 (FStar.Sequence.Base.seq uu___186 @x0))
       (HasType @x3 (FStar.Sequence.Permutation.index_fun uu___186 @x0 @x1)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(34,4-34,61)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.Sequence.Permutation.fsti(47,10-55,48); use=FStar.Sequence.Permutation.fst(34,4-34,61)
              (or
               label_2
               ;; def=FStar.Sequence.Permutation.fsti(47,10-55,48); use=FStar.Sequence.Permutation.fst(34,4-34,61)
               (iff
                ;; def=FStar.Sequence.Permutation.fsti(47,11-47,33); use=FStar.Sequence.Permutation.fst(34,4-34,61)
                (Valid
                 ;; def=FStar.Sequence.Permutation.fsti(47,11-47,33); use=FStar.Sequence.Permutation.fst(34,4-34,61)
                 (FStar.Sequence.Permutation.is_permutation uu___186 @x0 @x1 @x2 @x3))
                ;; def=FStar.Sequence.Permutation.fsti(49,11-55,47); use=FStar.Sequence.Permutation.fst(34,4-34,61)
                (and
                 ;; def=FStar.Sequence.Permutation.fsti(49,11-49,37); use=FStar.Sequence.Permutation.fst(34,4-34,61)
                 (=
                  (FStar.Sequence.Base.length uu___186 @x0 @x1)
                  (FStar.Sequence.Base.length uu___186 @x0 @x2))
                 ;; def=FStar.Sequence.Permutation.fsti(51,11-52,35); use=FStar.Sequence.Permutation.fst(34,4-34,61)
                 (forall ((@x6 Term) (@x7 Term))
                  (! (implies
                    (and
                     (HasType
                      @x6
                      (FStar.Sequence.Permutation.nat_at_most
                       (FStar.Sequence.Base.length uu___186 @x0 @x1)))
                     (HasType
                      @x7
                      (FStar.Sequence.Permutation.nat_at_most
                       (FStar.Sequence.Base.length uu___186 @x0 @x1)))
                     ;; def=FStar.Sequence.Permutation.fsti(52,13-52,19); use=FStar.Sequence.Permutation.fst(34,4-34,61)
                     (not (= @x6 @x7)))
                    ;; def=FStar.Sequence.Permutation.fsti(52,24-52,34); use=FStar.Sequence.Permutation.fst(34,4-34,61)
                    (not (= (ApplyTT @x3 @x6) (ApplyTT @x3 @x7))))
                   :pattern ((ApplyTT @x3 @x6) (ApplyTT @x3 @x7))
                   :qid @query.3))
                 ;; def=FStar.Sequence.Permutation.fsti(54,11-55,47); use=FStar.Sequence.Permutation.fst(34,4-34,61)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 uu___186 @x0 @x1))
                    ;; def=FStar.Sequence.Permutation.fsti(55,14-55,46); use=FStar.Sequence.Permutation.fst(34,4-34,61)
                    (=
                     (FStar.Sequence.Base.index uu___186 @x0 @x1 @x6)
                     (FStar.Sequence.Base.index uu___186 @x0 @x2 (ApplyTT @x3 @x6))))
                   :pattern ((FStar.Sequence.Base.index uu___186 @x0 @x2 (ApplyTT @x3 @x6)))
                   :qid @query.4))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(34,4-34,61)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(34,4-34,61)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(34,4-34,61)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(34,4-34,61)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(34,4-34,61)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Sequence.Permutation.fst(34,4-34,17)
             (=
              (Prims.l_and
               (Prims.l_and
                (Prims.eq2
                 U_zero
                 Prims.nat
                 (FStar.Sequence.Base.length uu___186 @x0 @x1)
                 (FStar.Sequence.Base.length uu___186 @x0 @x2))
                (Prims.l_Forall
                 U_zero
                 (FStar.Sequence.Permutation.nat_at_most
                  (FStar.Sequence.Base.length uu___186 @x0 @x1))
                 (Tm_abs_0098daa0964fb4af43bf99ee100ca4ee uu___186 @x0 @x1 @x3)))
               (Prims.l_Forall
                U_zero
                (Tm_refine_cbf770e524ca53b6017e68641a1ba216 uu___186 @x0 @x1)
                (Tm_abs_1f3514e997b1fc5859eebe26dbfc73ef uu___186 @x0 @x1 @x2 @x3)))
              (FStar.Sequence.Permutation.is_permutation uu___186 @x0 @x1 @x2 @x3)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(34,4-34,61)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(34,4-34,61)
             (ApplyTT @x4 @x5)))
           :qid @query.5)))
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

; QUERY ID: (FStar.Sequence.Permutation.reveal_is_permutation, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___202 () Universe)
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
 (! ;; def=FStar.Sequence.Permutation.fst(37,4-44,48); use=FStar.Sequence.Permutation.fst(45,5-45,34)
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
;   (s0: FStar.Sequence.Base.seq a)
;   (s1: FStar.Sequence.Base.seq a)
;   (f: FStar.Sequence.Permutation.index_fun s0)
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   (FStar.Sequence.Base.length s0 == FStar.Sequence.Base.length s1 ==>
;     (forall (x: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)).
;         (* - Could not prove post-condition *)
;         forall (y: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)).
;           Prims.hasEq (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)) /\
;           (x <> y ==>
;             Prims.hasEq (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0))))) /\
;   (FStar.Sequence.Base.length s0 == FStar.Sequence.Base.length s1 /\
;     (forall (x: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0))
;         (y: FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length s0)).
;         x <> y ==> f x <> f y) ==>
;     (forall (i: Prims.nat{i < FStar.Sequence.Base.length s0}).
;         (* - Subtyping check failed\n  - Expected type i: Prims.nat{i < FStar.Sequence.Base.length s1}\n    got type nat_at_most (FStar.Sequence.Base.length s0) *)
;         f i < FStar.Sequence.Base.length s0 ==> f i < FStar.Sequence.Base.length s1))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal_is_permutation_nopats’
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
       (HasType @x0 (Tm_type uu___202))
       (HasType @x1 (FStar.Sequence.Base.seq uu___202 @x0))
       (HasType @x2 (FStar.Sequence.Base.seq uu___202 @x0))
       (HasType @x3 (FStar.Sequence.Permutation.index_fun uu___202 @x0 @x1))
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=FStar.Sequence.Permutation.fst(39,11-44,47); use=FStar.Sequence.Permutation.fst(45,5-45,34)
      (and
       (implies
        ;; def=FStar.Sequence.Permutation.fst(39,11-39,37); use=FStar.Sequence.Permutation.fst(45,5-45,34)
        (=
         (FStar.Sequence.Base.length uu___202 @x0 @x1)
         (FStar.Sequence.Base.length uu___202 @x0 @x2))
        ;; def=FStar.Sequence.Permutation.fst(39,11-41,46); use=FStar.Sequence.Permutation.fst(45,5-45,34)
        (forall ((@x5 Term))
         (! (implies
           (HasType
            @x5
            (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length uu___202 @x0 @x1)))
           ;; def=FStar.Sequence.Permutation.fst(41,21-41,45); use=FStar.Sequence.Permutation.fst(45,5-45,34)
           (forall ((@x6 Term))
            (! (implies
              (HasType
               @x6
               (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length uu___202 @x0 @x1)))
              ;; def=FStar.Sequence.Permutation.fsti(40,29-40,81); use=FStar.Sequence.Permutation.fst(45,5-45,34)
              (and
               ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fst(41,29-41,30)
               (or
                label_1
                ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fst(45,5-45,34)
                (Valid
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fst(45,5-45,34)
                 (Prims.hasEq
                  U_zero
                  (FStar.Sequence.Permutation.nat_at_most
                   (FStar.Sequence.Base.length uu___202 @x0 @x1)))))
               (implies
                ;; def=FStar.Sequence.Permutation.fst(41,24-41,30); use=FStar.Sequence.Permutation.fst(45,5-45,34)
                (not (= @x5 @x6))
                ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fsti(40,57-40,81)
                (or
                 label_2
                 ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fst(45,5-45,34)
                 (Valid
                  ;; def=Prims.fst(90,23-90,30); use=FStar.Sequence.Permutation.fst(45,5-45,34)
                  (Prims.hasEq
                   U_zero
                   (FStar.Sequence.Permutation.nat_at_most
                    (FStar.Sequence.Base.length uu___202 @x0 @x1))))))))
             :qid @query.2)))
          :qid @query.1)))
       (implies
        ;; def=FStar.Sequence.Permutation.fst(39,11-41,46); use=FStar.Sequence.Permutation.fst(45,5-45,34)
        (and
         ;; def=FStar.Sequence.Permutation.fst(39,11-39,37); use=FStar.Sequence.Permutation.fst(45,5-45,34)
         (=
          (FStar.Sequence.Base.length uu___202 @x0 @x1)
          (FStar.Sequence.Base.length uu___202 @x0 @x2))
         ;; def=FStar.Sequence.Permutation.fst(41,11-41,46); use=FStar.Sequence.Permutation.fst(45,5-45,34)
         (forall ((@x5 Term) (@x6 Term))
          (! (implies
            (and
             (HasType
              @x5
              (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length uu___202 @x0 @x1)))
             (HasType
              @x6
              (FStar.Sequence.Permutation.nat_at_most (FStar.Sequence.Base.length uu___202 @x0 @x1)))
             ;; def=FStar.Sequence.Permutation.fst(41,24-41,30); use=FStar.Sequence.Permutation.fst(45,5-45,34)
             (not (= @x5 @x6)))
            ;; def=FStar.Sequence.Permutation.fst(41,35-41,45); use=FStar.Sequence.Permutation.fst(45,5-45,34)
            (not (= (ApplyTT @x3 @x5) (ApplyTT @x3 @x6))))
           :qid @query.3)))
        ;; def=FStar.Sequence.Permutation.fst(39,11-44,47); use=FStar.Sequence.Permutation.fst(45,5-45,34)
        (forall ((@x5 Term))
         (! (implies
           (and
            (HasType @x5 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 uu___202 @x0 @x1))
            ;; def=FStar.Sequence.Permutation.fsti(37,34-37,39); use=FStar.Sequence.Permutation.fst(45,5-45,34)
            (<
             (BoxInt_proj_0 (ApplyTT @x3 @x5))
             (BoxInt_proj_0 (FStar.Sequence.Base.length uu___202 @x0 @x1))))
           ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fst(44,41-44,46)
           (or
            label_3
            ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fst(45,5-45,34)
            (<
             (BoxInt_proj_0 (ApplyTT @x3 @x5))
             (BoxInt_proj_0 (FStar.Sequence.Base.length uu___202 @x0 @x2)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.Sequence.Permutation.reveal_is_permutation_nopats, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Sequence.Util.cons (Universe Term Term Term) Term)
(declare-fun Prims.guard_free (Term) Term)
; Equation for FStar.Sequence.Util.cons
;;; Fact-ids: Name FStar.Sequence.Util.cons; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(30,4-30,8); use=FStar.Sequence.Util.fst(30,4-30,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Sequence.Util.cons @u0 @x1 @x2 @x3)
     (FStar.Sequence.Base.append @u0 @x1 (FStar.Sequence.Base.singleton @u0 @x1 @x2) @x3))
    :pattern ((FStar.Sequence.Util.cons @u0 @x1 @x2 @x3))
    :qid equation_FStar.Sequence.Util.cons))
  :named equation_FStar.Sequence.Util.cons))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Util.cons; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(30,4-30,8); use=FStar.Sequence.Util.fst(30,4-30,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1)))
     (HasType (FStar.Sequence.Util.cons @u0 @x1 @x2 @x3) (FStar.Sequence.Base.seq @u0 @x1)))
    :pattern ((FStar.Sequence.Util.cons @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sequence.Util.cons))
  :named typing_FStar.Sequence.Util.cons))
; free var typing
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
(push) ;; push{1
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Prims.eqtype)
;   (s0: FStar.Sequence.Base.seq a)
;   (x: a)
;   (s1: FStar.Sequence.Base.seq a)
;   (j: Prims.nat).
;   (forall (_: Prims.squash (j < FStar.Sequence.Base.length (FStar.Sequence.Base.append s0 s1))).
;       (* - Could not prove post-condition *)
;       forall (b: FStar.Sequence.Base.seq a).
;         FStar.Sequence.Base.append s0 (FStar.Sequence.Util.cons x s1) == b ==>
;         (forall (b: FStar.Sequence.Base.seq a).
;             FStar.Sequence.Base.append s0 s1 == b ==>
;             (forall (b: Prims.nat).
;                 FStar.Sequence.Base.length s0 == b ==>
;                 (forall (k: Prims.pure_post Prims.prop).
;                     (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;                     (j < b == true ==>
;                       j < FStar.Sequence.Base.length b /\
;                       (forall (any_result: Prims.nat).
;                           j == any_result ==>
;                           (forall (any_result: a).
;                               FStar.Sequence.Base.index b j == any_result ==>
;                               j < FStar.Sequence.Base.length b))) /\
;                     (~(j < b = true) ==>
;                       (forall (b: Prims.bool).
;                           j < b == b ==>
;                           j < FStar.Sequence.Base.length b /\
;                           (forall (any_result: Prims.nat).
;                               j == any_result ==>
;                               (forall (any_result: a).
;                                   FStar.Sequence.Base.index b j == any_result ==>
;                                   j + 1 >= 0 /\ j + 1 < FStar.Sequence.Base.length b)))))))) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       j < FStar.Sequence.Base.length (FStar.Sequence.Base.append s0 s1) /\
;       (forall (pure_result: Prims.unit).
;           (match j < FStar.Sequence.Base.length s0 with
;             | true ->
;               FStar.Sequence.Base.index (FStar.Sequence.Base.append s0 s1) j ==
;               FStar.Sequence.Base.index (FStar.Sequence.Base.append s0
;                     (FStar.Sequence.Util.cons x s1))
;                 j
;             | _ ->
;               FStar.Sequence.Base.index (FStar.Sequence.Base.append s0 s1) j ==
;               FStar.Sequence.Base.index (FStar.Sequence.Base.append s0
;                     (FStar.Sequence.Util.cons x s1))
;                 (j + 1)) ==>
;           p pure_result) ==>
;       (forall (b: Prims.nat).
;           FStar.Sequence.Base.length (FStar.Sequence.Base.append s0 s1) == b ==>
;           (forall (k: Prims.pure_post Prims.unit).
;               (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;               (j < b == true ==> (forall (any_result: Prims.unit). k any_result)) /\
;               (~(j < b = true) ==>
;                 (forall (b: Prims.bool).
;                     j < b == b ==> (forall (any_result: Prims.unit). k any_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let split3_index’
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
       (HasType @x1 (FStar.Sequence.Base.seq U_zero @x0))
       (HasType @x2 @x0)
       (HasType @x3 (FStar.Sequence.Base.seq U_zero @x0))
       (HasType @x4 Prims.nat))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=FStar.Sequence.Permutation.fst(58,3-60,11); use=FStar.Sequence.Permutation.fst(58,3-60,11)
       (forall ((@x5 Term))
        (! (implies
          (HasType
           @x5
           (Prims.squash
            (Prims.b2t
             (Prims.op_LessThan
              @x4
              (FStar.Sequence.Base.length U_zero @x0 (FStar.Sequence.Base.append U_zero @x0 @x1 @x3))))))
          ;; def=Prims.fst(381,28-381,49); use=FStar.Sequence.Permutation.fst(58,3-60,11)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (FStar.Sequence.Base.seq U_zero @x0))
              ;; def=FStar.Sequence.Permutation.fst(52,10-52,37); use=FStar.Sequence.Permutation.fst(58,3-60,11)
              (=
               (FStar.Sequence.Base.append
                U_zero
                @x0
                @x1
                (FStar.Sequence.Util.cons U_zero @x0 @x2 @x3))
               @x6))
             ;; def=Prims.fst(381,28-381,49); use=FStar.Sequence.Permutation.fst(58,3-60,11)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (FStar.Sequence.Base.seq U_zero @x0))
                 ;; def=FStar.Sequence.Permutation.fst(53,10-53,29); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                 (= (FStar.Sequence.Base.append U_zero @x0 @x1 @x3) @x7))
                ;; def=Prims.fst(381,28-381,49); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 Prims.nat)
                    ;; def=FStar.Sequence.Permutation.fst(54,10-54,25); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                    (= (FStar.Sequence.Base.length U_zero @x0 @x1) @x8))
                   ;; def=FStar.Sequence.Permutation.fst(58,3-60,11); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 (Prims.pure_post U_zero Prims.prop))
                       ;; def=Prims.fst(368,29-368,90); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                       (forall ((@x10 Term))
                        (! ;; def=Prims.fst(368,86-368,89); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                         (Valid
                          ;; def=Prims.fst(368,86-368,89); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                          (ApplyTT @x9 @x10))
                         :pattern ((ApplyTT @x9 @x10))
                         :qid @query.6)))
                      ;; def=Prims.fst(355,2-355,39); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                      (and
                       (implies
                        ;; def=FStar.Sequence.Permutation.fst(55,9-55,14); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                        (= (Prims.op_LessThan @x4 @x8) (BoxBool true))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                        (and
                         ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fst(55,31-55,32)
                         (or
                          label_1
                          ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                          (<
                           (BoxInt_proj_0 @x4)
                           (BoxInt_proj_0 (FStar.Sequence.Base.length U_zero @x0 @x7))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                         (forall ((@x10 Term))
                          (! (implies
                            (and
                             (HasType @x10 Prims.nat)
                             ;; def=FStar.Sequence.Base.fsti(72,37-72,38); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                             (= @x4 @x10))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                            (forall ((@x11 Term))
                             (! (implies
                               (and
                                (HasType @x11 @x0)
                                ;; def=Prims.fst(160,41-160,42); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                                (= (FStar.Sequence.Base.index U_zero @x0 @x7 @x4) @x11))
                               ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fst(55,46-55,47)
                               (or
                                label_2
                                ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                                (<
                                 (BoxInt_proj_0 @x4)
                                 (BoxInt_proj_0 (FStar.Sequence.Base.length U_zero @x0 @x6)))))
                              :qid @query.8)))
                           :qid @query.7))))
                       (implies
                        ;; def=Prims.fst(355,19-355,21); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                        (not
                         ;; def=FStar.Sequence.Permutation.fst(55,9-55,14); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                         (= (Prims.op_LessThan @x4 @x8) (BoxBool true)))
                        ;; def=Prims.fst(381,28-381,49); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType @x10 Prims.bool)
                            ;; def=FStar.Sequence.Permutation.fst(55,9-56,44); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                            (= (Prims.op_LessThan @x4 @x8) @x10))
                           ;; def=Prims.fst(427,77-427,89); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                           (and
                            ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fst(56,22-56,23)
                            (or
                             label_3
                             ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                             (<
                              (BoxInt_proj_0 @x4)
                              (BoxInt_proj_0 (FStar.Sequence.Base.length U_zero @x0 @x7))))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                            (forall ((@x11 Term))
                             (! (implies
                               (and
                                (HasType @x11 Prims.nat)
                                ;; def=FStar.Sequence.Base.fsti(72,37-72,38); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                                (= @x4 @x11))
                               ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                               (forall ((@x12 Term))
                                (! (implies
                                  (and
                                   (HasType @x12 @x0)
                                   ;; def=Prims.fst(160,41-160,42); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                                   (= (FStar.Sequence.Base.index U_zero @x0 @x7 @x4) @x12))
                                  ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                                  (and
                                   ;; def=Prims.fst(642,18-642,24); use=FStar.Sequence.Permutation.fst(56,37-56,44)
                                   (or
                                    label_4
                                    ;; def=Prims.fst(642,18-642,24); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                                    (>=
                                     (BoxInt_proj_0 (Prims.op_Addition @x4 (BoxInt 1)))
                                     (BoxInt_proj_0 (BoxInt 0))))
                                   ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fst(56,37-56,44)
                                   (or
                                    label_5
                                    ;; def=FStar.Sequence.Base.fsti(72,44-72,56); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                                    (<
                                     (BoxInt_proj_0 (Prims.op_Addition @x4 (BoxInt 1)))
                                     (BoxInt_proj_0 (FStar.Sequence.Base.length U_zero @x0 @x6))))))
                                 :qid @query.11)))
                              :qid @query.10))))
                          :qid @query.9)))))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Prims.pure_post U_zero Prims.unit))
           ;; def=FStar.Sequence.Permutation.fst(50,14-50,43); use=FStar.Sequence.Permutation.fst(58,3-60,11)
           (<
            (BoxInt_proj_0 @x4)
            (BoxInt_proj_0
             (FStar.Sequence.Base.length U_zero @x0 (FStar.Sequence.Base.append U_zero @x0 @x1 @x3))))
           ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(58,3-60,11)
           (forall ((@x6 Term))
            (! (implies
              (and
               (or label_6 (HasType @x6 Prims.unit))
               (let ((@lb7 (Prims.op_LessThan @x4 (FStar.Sequence.Base.length U_zero @x0 @x1))))
                (ite
                 (= @lb7 (BoxBool true))
                 ;; def=FStar.Sequence.Permutation.fst(55,20-55,47); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                 (or
                  label_7
                  ;; def=FStar.Sequence.Permutation.fst(55,20-55,47); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                  (=
                   (FStar.Sequence.Base.index
                    U_zero
                    @x0
                    (FStar.Sequence.Base.append U_zero @x0 @x1 @x3)
                    @x4)
                   (FStar.Sequence.Base.index
                    U_zero
                    @x0
                    (FStar.Sequence.Base.append
                     U_zero
                     @x0
                     @x1
                     (FStar.Sequence.Util.cons U_zero @x0 @x2 @x3))
                    @x4)))
                 ;; def=FStar.Sequence.Permutation.fst(56,11-56,44); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                 (or
                  label_8
                  ;; def=FStar.Sequence.Permutation.fst(56,11-56,44); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                  (=
                   (FStar.Sequence.Base.index
                    U_zero
                    @x0
                    (FStar.Sequence.Base.append U_zero @x0 @x1 @x3)
                    @x4)
                   (FStar.Sequence.Base.index
                    U_zero
                    @x0
                    (FStar.Sequence.Base.append
                     U_zero
                     @x0
                     @x1
                     (FStar.Sequence.Util.cons U_zero @x0 @x2 @x3))
                    (Prims.op_Addition @x4 (BoxInt 1))))))))
              ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(58,3-60,11)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(58,3-60,11)
               (ApplyTT @x5 @x6)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(58,3-60,11)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                (ApplyTT @x5 @x6)))
             :qid @query.13)))
          ;; def=Prims.fst(381,28-381,49); use=FStar.Sequence.Permutation.fst(58,3-60,11)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 Prims.nat)
              ;; def=FStar.Sequence.Permutation.fst(58,8-58,37); use=FStar.Sequence.Permutation.fst(58,8-58,37)
              (=
               (FStar.Sequence.Base.length
                U_zero
                @x0
                (FStar.Sequence.Base.append U_zero @x0 @x1 @x3))
               @x6))
             ;; def=Prims.fst(368,4-368,99); use=FStar.Sequence.Permutation.fst(58,3-60,11)
             (forall ((@x7 Term))
              (! (implies
                (and
                 (HasType @x7 (Prims.pure_post U_zero Prims.unit))
                 ;; def=Prims.fst(368,4-368,99); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                 (forall ((@x8 Term))
                  (! (implies
                    ;; def=Prims.fst(368,75-368,81); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                    (Valid
                     ;; def=Prims.fst(368,75-368,81); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                     (ApplyTT @x5 @x8))
                    ;; def=Prims.fst(368,86-368,89); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                    (Valid
                     ;; def=Prims.fst(368,86-368,89); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                     (ApplyTT @x7 @x8)))
                   :weight 0
                   :pattern ((ApplyTT @x7 @x8))
                   :qid @query.16)))
                ;; def=Prims.fst(355,2-355,39); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                (and
                 (implies
                  ;; def=FStar.Sequence.Permutation.fst(59,7-59,12); use=FStar.Sequence.Permutation.fst(59,7-59,12)
                  (= (Prims.op_LessThan @x4 @x6) (BoxBool true))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                  (forall ((@x8 Term))
                   (! (implies
                     (HasType @x8 Prims.unit)
                     ;; def=Prims.fst(419,90-419,102); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                     (Valid
                      ;; def=Prims.fst(419,90-419,102); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                      (ApplyTT @x7 @x8)))
                    :qid @query.17)))
                 (implies
                  ;; def=Prims.fst(355,19-355,21); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                  (not
                   ;; def=FStar.Sequence.Permutation.fst(59,7-59,12); use=FStar.Sequence.Permutation.fst(59,7-59,12)
                   (= (Prims.op_LessThan @x4 @x6) (BoxBool true)))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 Prims.bool)
                      ;; def=FStar.Sequence.Permutation.fst(59,7-60,11); use=FStar.Sequence.Permutation.fst(59,7-60,11)
                      (= (Prims.op_LessThan @x4 @x6) @x8))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                     (forall ((@x9 Term))
                      (! (implies
                        (HasType @x9 Prims.unit)
                        ;; def=Prims.fst(419,90-419,102); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                        (Valid
                         ;; def=Prims.fst(419,90-419,102); use=FStar.Sequence.Permutation.fst(58,3-60,11)
                         (ApplyTT @x7 @x9)))
                       :qid @query.19)))
                    :qid @query.18)))))
               :qid @query.15)))
            :qid @query.14)))
         :qid @query.12))))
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

; QUERY ID: (FStar.Sequence.Permutation.split3_index, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun FStar.Sequence.Base.op_Dollar_At (Universe Term) Term)
(declare-fun FStar.Sequence.Base.op_Dollar_At@tok (Universe) Term)
(declare-fun FStar.Sequence.Util.count (Term Term Term) Term)
(declare-fun FStar.Sequence.Util.count@tok () Term)
(declare-fun FStar.Sequence.Util.count_matches (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Sequence.Util.count_matches.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.Sequence.Util.head (Universe Term Term) Term)
(declare-fun FStar.Sequence.Util.tail (Universe Term Term) Term)
; x: a -> s: FStar.Sequence.Base.seq a -> Prims.nat
(declare-fun Tm_arrow_5d331b22b233f4bf170711b7f83526b1 () Term)
; s: seq _ -> i: Prims.nat{i < length s} -> _
(declare-fun Tm_arrow_72f0fdbd9fbadc437df8b360942411ad (Universe Term) Term)
; s: seq _ -> i: Prims.nat{i < length s} -> _
(declare-fun Tm_arrow_7b777d852dd60b8b06f288bac3e015c7 (Universe) Term)
; _: a -> Prims.bool
(declare-fun Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 (Term Universe) Term)
(declare-fun Tm_refine_d9db5d844b74566014f7956410e13460 (Universe Term) Term)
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
;;; Fact-ids: Name FStar.Sequence.Util.count_matches; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(50,8-50,21); use=FStar.Sequence.Util.fst(50,8-50,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Sequence.Util.count_matches @u0 @x1 @x2 @x3)
     (FStar.Sequence.Util.count_matches.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.Sequence.Util.count_matches @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.Sequence.Util.count_matches.fuel_instrumented))
  :named @fuel_correspondence_FStar.Sequence.Util.count_matches.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Sequence.Util.count_matches; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(50,8-50,21); use=FStar.Sequence.Util.fst(50,8-50,21)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Sequence.Util.count_matches.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.Sequence.Util.count_matches.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.Sequence.Util.count_matches.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.Sequence.Util.count_matches.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Sequence.Util.count_matches.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Sequence.Util.head; Namespace FStar.Sequence.Util
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.op_Dollar_At @u0 @x1)
     (ApplyTT (FStar.Sequence.Base.op_Dollar_At@tok @u0) @x1))
    :pattern ((FStar.Sequence.Base.op_Dollar_At @u0 @x1))
    :qid @kick_partial_app_0b53c8f19a80d46b5fd6396581a5ee7c))
  :named @kick_partial_app_0b53c8f19a80d46b5fd6396581a5ee7c))
; kick_partial_app
;;; Fact-ids: Name FStar.Sequence.Util.fold_back; Namespace FStar.Sequence.Util
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.op_Dollar_At @u0 @x1)
     (ApplyTT (FStar.Sequence.Base.op_Dollar_At@tok @u0) @x1))
    :pattern ((FStar.Sequence.Base.op_Dollar_At @u0 @x1))
    :qid @kick_partial_app_ce25de9ad11c9a1534e0455c112af5ff))
  :named @kick_partial_app_ce25de9ad11c9a1534e0455c112af5ff))
; kick_partial_app
;;; Fact-ids: Name FStar.Sequence.Util.un_build; Namespace FStar.Sequence.Util
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.op_Dollar_At @u0 @x1)
     (ApplyTT (FStar.Sequence.Base.op_Dollar_At@tok @u0) @x1))
    :pattern ((FStar.Sequence.Base.op_Dollar_At @u0 @x1))
    :qid @kick_partial_app_d5110c5c68f1407e433859a75ed5ade7))
  :named @kick_partial_app_d5110c5c68f1407e433859a75ed5ade7))
; interpretation_Tm_arrow_72f0fdbd9fbadc437df8b360942411ad
;;; Fact-ids: Name FStar.Sequence.Base.op_Dollar_At; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,27-73,16); use=FStar.Sequence.Base.fsti(73,0-73,16)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_72f0fdbd9fbadc437df8b360942411ad @u1 @x2))
     (and
      ;; def=FStar.Sequence.Base.fsti(72,27-73,16); use=FStar.Sequence.Base.fsti(73,0-73,16)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.Sequence.Base.seq @u1 @x2))
          (HasType @x4 (Tm_refine_cbf770e524ca53b6017e68641a1ba216 @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x2))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_72f0fdbd9fbadc437df8b360942411ad.1))
      (IsTotFun @x0)
      ;; def=FStar.Sequence.Base.fsti(72,27-73,16); use=FStar.Sequence.Base.fsti(73,0-73,16)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (FStar.Sequence.Base.seq @u1 @x2)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_72f0fdbd9fbadc437df8b360942411ad.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_72f0fdbd9fbadc437df8b360942411ad @u1 @x2)))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_72f0fdbd9fbadc437df8b360942411ad))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_72f0fdbd9fbadc437df8b360942411ad))
; interpretation_Tm_arrow_7b777d852dd60b8b06f288bac3e015c7
;;; Fact-ids: Name FStar.Sequence.Base.op_Dollar_At; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,16-73,16); use=FStar.Sequence.Base.fsti(73,0-73,16)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7b777d852dd60b8b06f288bac3e015c7 @u1))
     (and
      ;; def=FStar.Sequence.Base.fsti(72,16-73,16); use=FStar.Sequence.Base.fsti(73,0-73,16)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Tm_type @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_arrow_72f0fdbd9fbadc437df8b360942411ad @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Sequence.Base_interpretation_Tm_arrow_7b777d852dd60b8b06f288bac3e015c7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7b777d852dd60b8b06f288bac3e015c7 @u1)))
    :qid FStar.Sequence.Base_interpretation_Tm_arrow_7b777d852dd60b8b06f288bac3e015c7))
  :named FStar.Sequence.Base_interpretation_Tm_arrow_7b777d852dd60b8b06f288bac3e015c7))
; interpretation_Tm_arrow_5d331b22b233f4bf170711b7f83526b1
;;; Fact-ids: Name FStar.Sequence.Util.count; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(51,8-67,36); use=FStar.Sequence.Util.fst(67,14-67,53)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_5d331b22b233f4bf170711b7f83526b1)
     (and
      ;; def=FStar.Sequence.Util.fst(51,8-67,36); use=FStar.Sequence.Util.fst(67,14-67,53)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 @x1)
          (HasType @x3 (FStar.Sequence.Base.seq U_zero @x1)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3) Prims.nat))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.Sequence.Util_interpretation_Tm_arrow_5d331b22b233f4bf170711b7f83526b1.1))
      (IsTotFun @x0)
      ;; def=FStar.Sequence.Util.fst(51,8-67,36); use=FStar.Sequence.Util.fst(67,14-67,53)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Sequence.Util_interpretation_Tm_arrow_5d331b22b233f4bf170711b7f83526b1.2))
      ;; def=FStar.Sequence.Util.fst(51,8-67,36); use=FStar.Sequence.Util.fst(67,14-67,53)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Sequence.Util_interpretation_Tm_arrow_5d331b22b233f4bf170711b7f83526b1.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_5d331b22b233f4bf170711b7f83526b1))
    :qid FStar.Sequence.Util_interpretation_Tm_arrow_5d331b22b233f4bf170711b7f83526b1))
  :named FStar.Sequence.Util_interpretation_Tm_arrow_5d331b22b233f4bf170711b7f83526b1))
; interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: Name FStar.Sequence.Util.count_matches; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(50,24-50,48); use=FStar.Sequence.Util.fst(50,39-50,48)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2))
     (and
      ;; def=FStar.Sequence.Util.fst(50,24-50,48); use=FStar.Sequence.Util.fst(50,39-50,48)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.bool))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Sequence.Util_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2)))
    :qid FStar.Sequence.Util_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named FStar.Sequence.Util_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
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
; Equation for FStar.Sequence.Base.op_Dollar_At
;;; Fact-ids: Name FStar.Sequence.Base.op_Dollar_At; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(73,5-73,7); use=FStar.Sequence.Base.fsti(73,5-73,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.Sequence.Base.op_Dollar_At @u0 @x1)
     (ApplyTT (FStar.Sequence.Base.index@tok @u0) @x1))
    :pattern ((FStar.Sequence.Base.op_Dollar_At @u0 @x1))
    :qid equation_FStar.Sequence.Base.op_Dollar_At))
  :named equation_FStar.Sequence.Base.op_Dollar_At))
; Equation for FStar.Sequence.Util.head
;;; Fact-ids: Name FStar.Sequence.Util.head; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(32,4-32,8); use=FStar.Sequence.Util.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Sequence.Util.head @u0 @x1 @x2)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Sequence.Base.op_Dollar_At@tok @u0) @x1) @x2) (BoxInt 0)))
    :pattern ((FStar.Sequence.Util.head @u0 @x1 @x2))
    :qid equation_FStar.Sequence.Util.head))
  :named equation_FStar.Sequence.Util.head))
; Equation for FStar.Sequence.Util.tail
;;; Fact-ids: Name FStar.Sequence.Util.tail; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(34,4-34,8); use=FStar.Sequence.Util.fst(34,4-34,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Sequence.Util.tail @u0 @x1 @x2) (FStar.Sequence.Base.drop @u0 @x1 @x2 (BoxInt 1)))
    :pattern ((FStar.Sequence.Util.tail @u0 @x1 @x2))
    :qid equation_FStar.Sequence.Util.tail))
  :named equation_FStar.Sequence.Util.tail))
; Equation for fuel-instrumented recursive function: FStar.Sequence.Util.count_matches
;;; Fact-ids: Name FStar.Sequence.Util.count_matches; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(50,8-50,21); use=FStar.Sequence.Util.fst(50,8-50,21)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
      (HasType @x4 (FStar.Sequence.Base.seq @u1 @x2)))
     (=
      (FStar.Sequence.Util.count_matches.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let
        ((@lb5 (Prims.op_Equality Prims.int (FStar.Sequence.Base.length @u1 @x2 @x4) (BoxInt 0))))
       (ite
        (= @lb5 (BoxBool true))
        (BoxInt 0)
        (let ((@lb6 (ApplyTT @x3 (FStar.Sequence.Util.head @u1 @x2 @x4))))
         (ite
          (= @lb6 (BoxBool true))
          (Prims.op_Addition
           (BoxInt 1)
           (FStar.Sequence.Util.count_matches.fuel_instrumented
            @u0
            @u1
            @x2
            @x3
            (FStar.Sequence.Util.tail @u1 @x2 @x4)))
          (FStar.Sequence.Util.count_matches.fuel_instrumented
           @u0
           @u1
           @x2
           @x3
           (FStar.Sequence.Util.tail @u1 @x2 @x4))))))))
    :weight 0
    :pattern ((FStar.Sequence.Util.count_matches.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.Sequence.Util.count_matches.fuel_instrumented))
  :named equation_with_fuel_FStar.Sequence.Util.count_matches.fuel_instrumented))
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
; function token typing
;;; Fact-ids: Name FStar.Sequence.Base.op_Dollar_At; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(73,5-73,7); use=FStar.Sequence.Base.fsti(73,5-73,7)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.Sequence.Base.op_Dollar_At@tok @u0)
     (Tm_arrow_7b777d852dd60b8b06f288bac3e015c7 @u0))
    :pattern ((FStar.Sequence.Base.op_Dollar_At@tok @u0))
    :qid function_token_typing_FStar.Sequence.Base.op_Dollar_At))
  :named function_token_typing_FStar.Sequence.Base.op_Dollar_At))
; function token typing
;;; Fact-ids: Name FStar.Sequence.Util.count; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,4-67,9); use=FStar.Sequence.Util.fst(67,4-67,9)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType FStar.Sequence.Util.count@tok Tm_arrow_5d331b22b233f4bf170711b7f83526b1))
     ;; def=FStar.Sequence.Util.fst(67,4-67,9); use=FStar.Sequence.Util.fst(67,4-67,9)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.Sequence.Util.count@tok @x1) @x2) @x3)
        (FStar.Sequence.Util.count @x1 @x2 @x3))
       :pattern ((FStar.Sequence.Util.count @x1 @x2 @x3))
       :qid function_token_typing_FStar.Sequence.Util.count.1)))
    :pattern ((ApplyTT @x0 FStar.Sequence.Util.count@tok))
    :qid function_token_typing_FStar.Sequence.Util.count))
  :named function_token_typing_FStar.Sequence.Util.count))
; haseq for Tm_refine_d9db5d844b74566014f7956410e13460
;;; Fact-ids: Name FStar.Sequence.Util.head; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(32,12-32,35); use=FStar.Sequence.Util.fst(32,12-32,35)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d9db5d844b74566014f7956410e13460 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Sequence.Base.seq @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_d9db5d844b74566014f7956410e13460 @u0 @x1))))
    :qid haseqTm_refine_d9db5d844b74566014f7956410e13460))
  :named haseqTm_refine_d9db5d844b74566014f7956410e13460))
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
; kinding_Tm_arrow_5d331b22b233f4bf170711b7f83526b1
;;; Fact-ids: Name FStar.Sequence.Util.count; Namespace FStar.Sequence.Util
(assert
 (! (HasType Tm_arrow_5d331b22b233f4bf170711b7f83526b1 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_5d331b22b233f4bf170711b7f83526b1))
; kinding_Tm_arrow_72f0fdbd9fbadc437df8b360942411ad
;;; Fact-ids: Name FStar.Sequence.Base.op_Dollar_At; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,27-73,16); use=FStar.Sequence.Base.fsti(73,0-73,16)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_72f0fdbd9fbadc437df8b360942411ad @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_72f0fdbd9fbadc437df8b360942411ad @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_72f0fdbd9fbadc437df8b360942411ad))
  :named kinding_Tm_arrow_72f0fdbd9fbadc437df8b360942411ad))
; kinding_Tm_arrow_7b777d852dd60b8b06f288bac3e015c7
;;; Fact-ids: Name FStar.Sequence.Base.op_Dollar_At; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(72,16-73,16); use=FStar.Sequence.Base.fsti(73,0-73,16)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_7b777d852dd60b8b06f288bac3e015c7 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_7b777d852dd60b8b06f288bac3e015c7 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_7b777d852dd60b8b06f288bac3e015c7))
  :named kinding_Tm_arrow_7b777d852dd60b8b06f288bac3e015c7))
; kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: Name FStar.Sequence.Util.count_matches; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(50,24-50,48); use=FStar.Sequence.Util.fst(50,39-50,48)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.Sequence.Util.head; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(32,12-32,35); use=FStar.Sequence.Util.fst(32,12-32,35)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d9db5d844b74566014f7956410e13460 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Sequence.Base.seq @u2 @x3))
      ;; def=FStar.Sequence.Util.fst(32,21-32,33); use=FStar.Sequence.Util.fst(32,21-32,33)
      (> (BoxInt_proj_0 (FStar.Sequence.Base.length @u2 @x3 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d9db5d844b74566014f7956410e13460 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_d9db5d844b74566014f7956410e13460))
  :named refinement_interpretation_Tm_refine_d9db5d844b74566014f7956410e13460))
; refinement kinding
;;; Fact-ids: Name FStar.Sequence.Util.head; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(32,12-32,35); use=FStar.Sequence.Util.fst(32,12-32,35)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_d9db5d844b74566014f7956410e13460 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d9db5d844b74566014f7956410e13460 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d9db5d844b74566014f7956410e13460))
  :named refinement_kinding_Tm_refine_d9db5d844b74566014f7956410e13460))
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
;;; Fact-ids: Name FStar.Sequence.Base.op_Dollar_At; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(73,5-73,7); use=FStar.Sequence.Base.fsti(73,5-73,7)
  (forall ((@u0 Universe))
   (! ;; def=FStar.Sequence.Base.fsti(73,5-73,7); use=FStar.Sequence.Base.fsti(73,5-73,7)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (FStar.Sequence.Base.op_Dollar_At@tok @u0) @x1)
       (FStar.Sequence.Base.op_Dollar_At @u0 @x1))
      :pattern ((ApplyTT (FStar.Sequence.Base.op_Dollar_At@tok @u0) @x1))
      :pattern ((FStar.Sequence.Base.op_Dollar_At @u0 @x1))
      :qid token_correspondence_FStar.Sequence.Base.op_Dollar_At.1))
    :pattern ((FStar.Sequence.Base.op_Dollar_At@tok @u0))
    :qid token_correspondence_FStar.Sequence.Base.op_Dollar_At))
  :named token_correspondence_FStar.Sequence.Base.op_Dollar_At))
; Name-token correspondence
;;; Fact-ids: Name FStar.Sequence.Util.count; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,4-67,9); use=FStar.Sequence.Util.fst(67,4-67,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.Sequence.Util.count@tok @x0) @x1) @x2)
     (FStar.Sequence.Util.count @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.Sequence.Util.count@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.Sequence.Util.count))
  :named token_correspondence_FStar.Sequence.Util.count))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Sequence.Util.count_matches; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(50,8-50,21); use=FStar.Sequence.Util.fst(50,8-50,21)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1))
      (HasType @x4 (FStar.Sequence.Base.seq @u1 @x2)))
     (HasType (FStar.Sequence.Util.count_matches.fuel_instrumented @u0 @u1 @x2 @x3 @x4) Prims.nat))
    :pattern ((FStar.Sequence.Util.count_matches.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.Sequence.Util.count_matches.fuel_instrumented))
  :named token_correspondence_FStar.Sequence.Util.count_matches.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Sequence.Base.op_Dollar_At; Namespace FStar.Sequence.Base
(assert
 (! ;; def=FStar.Sequence.Base.fsti(73,5-73,7); use=FStar.Sequence.Base.fsti(73,5-73,7)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType
      (FStar.Sequence.Base.op_Dollar_At @u0 @x1)
      (Tm_arrow_72f0fdbd9fbadc437df8b360942411ad @u0 @x1)))
    :pattern ((FStar.Sequence.Base.op_Dollar_At @u0 @x1))
    :qid typing_FStar.Sequence.Base.op_Dollar_At))
  :named typing_FStar.Sequence.Base.op_Dollar_At))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Util.count; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,4-67,9); use=FStar.Sequence.Util.fst(67,4-67,9)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (FStar.Sequence.Base.seq U_zero @x0)))
     (HasType (FStar.Sequence.Util.count @x0 @x1 @x2) Prims.nat))
    :pattern ((FStar.Sequence.Util.count @x0 @x1 @x2))
    :qid typing_FStar.Sequence.Util.count))
  :named typing_FStar.Sequence.Util.count))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Util.count_matches; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(50,8-50,21); use=FStar.Sequence.Util.fst(50,8-50,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))
      (HasType @x3 (FStar.Sequence.Base.seq @u0 @x1)))
     (HasType (FStar.Sequence.Util.count_matches @u0 @x1 @x2 @x3) Prims.nat))
    :pattern ((FStar.Sequence.Util.count_matches @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sequence.Util.count_matches))
  :named typing_FStar.Sequence.Util.count_matches))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Util.head; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(32,4-32,8); use=FStar.Sequence.Util.fst(32,4-32,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_d9db5d844b74566014f7956410e13460 @u0 @x1)))
     (HasType (FStar.Sequence.Util.head @u0 @x1 @x2) @x1))
    :pattern ((FStar.Sequence.Util.head @u0 @x1 @x2))
    :qid typing_FStar.Sequence.Util.head))
  :named typing_FStar.Sequence.Util.head))
; free var typing
;;; Fact-ids: Name FStar.Sequence.Util.tail; Namespace FStar.Sequence.Util
(assert
 (! ;; def=FStar.Sequence.Util.fst(34,4-34,8); use=FStar.Sequence.Util.fst(34,4-34,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_d9db5d844b74566014f7956410e13460 @u0 @x1)))
     (HasType (FStar.Sequence.Util.tail @u0 @x1 @x2) (FStar.Sequence.Base.seq @u0 @x1)))
    :pattern ((FStar.Sequence.Util.tail @u0 @x1 @x2))
    :qid typing_FStar.Sequence.Util.tail))
  :named typing_FStar.Sequence.Util.tail))
(push) ;; push{1
; a : Prims.eqtype (Prims.eqtype)
(declare-fun x_9cd1733a5204f989dbb2f01d5984df93_0 () Term)
; binder_x_9cd1733a5204f989dbb2f01d5984df93_0
;;; Fact-ids: 
(assert
 (! (HasType x_9cd1733a5204f989dbb2f01d5984df93_0 Prims.eqtype)
  :named binder_x_9cd1733a5204f989dbb2f01d5984df93_0))
; x : a (a)
(declare-fun x_157b99e815dc43d99415725267e9c452_1 () Term)
; binder_x_157b99e815dc43d99415725267e9c452_1
;;; Fact-ids: 
(assert
 (! (HasType x_157b99e815dc43d99415725267e9c452_1 x_9cd1733a5204f989dbb2f01d5984df93_0)
  :named binder_x_157b99e815dc43d99415725267e9c452_1))
; s : s: FStar.Sequence.Base.seq a {FStar.Sequence.Util.count x s > 0} (s: FStar.Sequence.Base.seq a {FStar.Sequence.Util.count x s > 0})
(declare-fun x_34c432b010d97e5389152e247575bf9d_2 () Term)
(declare-fun Tm_refine_216ab7ea67c2528ed549ada878899da7 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_216ab7ea67c2528ed549ada878899da7 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_216ab7ea67c2528ed549ada878899da7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(62,31-62,57); use=FStar.Sequence.Permutation.fst(62,31-62,57)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_216ab7ea67c2528ed549ada878899da7)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.Sequence.Permutation.fst(62,41-62,54); use=FStar.Sequence.Permutation.fst(62,41-62,54)
      (>
       (BoxInt_proj_0
        (FStar.Sequence.Util.count
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_157b99e815dc43d99415725267e9c452_1
         @x1))
       (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_216ab7ea67c2528ed549ada878899da7))
    :qid refinement_interpretation_Tm_refine_216ab7ea67c2528ed549ada878899da7))
  :named refinement_interpretation_Tm_refine_216ab7ea67c2528ed549ada878899da7))
; haseq for Tm_refine_216ab7ea67c2528ed549ada878899da7
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_216ab7ea67c2528ed549ada878899da7))
   (Valid (Prims.hasEq U_zero (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_216ab7ea67c2528ed549ada878899da7))
; binder_x_34c432b010d97e5389152e247575bf9d_2
;;; Fact-ids: 
(assert
 (! (HasType x_34c432b010d97e5389152e247575bf9d_2 Tm_refine_216ab7ea67c2528ed549ada878899da7)
  :named binder_x_34c432b010d97e5389152e247575bf9d_2))
(declare-fun Tm_refine_8a3f210f57bdcc0789592f9b104716b7 (Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(62,32-78,5); use=FStar.Sequence.Permutation.fst(62,32-78,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_8a3f210f57bdcc0789592f9b104716b7 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_8a3f210f57bdcc0789592f9b104716b7 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8a3f210f57bdcc0789592f9b104716b7))
  :named refinement_kinding_Tm_refine_8a3f210f57bdcc0789592f9b104716b7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(62,32-78,5); use=FStar.Sequence.Permutation.fst(62,32-78,5)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8a3f210f57bdcc0789592f9b104716b7 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Sequence.Base.seq U_zero @x2))
      ;; def=FStar.Sequence.Permutation.fst(62,41-62,54); use=FStar.Sequence.Permutation.fst(62,41-62,54)
      (> (BoxInt_proj_0 (FStar.Sequence.Util.count @x2 @x3 @x1)) (BoxInt_proj_0 (BoxInt 0)))
      ;; def=FStar.Sequence.Permutation.fst(68,4-78,5); use=FStar.Sequence.Permutation.fst(68,4-78,5)
      ;; def=FStar.Sequence.Permutation.fst(68,4-78,5); use=FStar.Sequence.Permutation.fst(68,4-78,5)
      (Valid
       ;; def=FStar.Sequence.Permutation.fst(68,4-78,5); use=FStar.Sequence.Permutation.fst(68,4-78,5)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (FStar.Sequence.Base.length U_zero @x2 @x1)
        (FStar.Sequence.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_34c432b010d97e5389152e247575bf9d_2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8a3f210f57bdcc0789592f9b104716b7 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_8a3f210f57bdcc0789592f9b104716b7))
  :named refinement_interpretation_Tm_refine_8a3f210f57bdcc0789592f9b104716b7))
; haseq for Tm_refine_8a3f210f57bdcc0789592f9b104716b7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(62,32-78,5); use=FStar.Sequence.Permutation.fst(62,32-78,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8a3f210f57bdcc0789592f9b104716b7 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Sequence.Base.seq U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_8a3f210f57bdcc0789592f9b104716b7 @x0 @x1))))
    :qid haseqTm_refine_8a3f210f57bdcc0789592f9b104716b7))
  :named haseqTm_refine_8a3f210f57bdcc0789592f9b104716b7))
(declare-fun FStar.Sequence.Permutation.find (Term Term Term) Term)

(declare-fun Tm_refine_041184e7575ca13886758566367e44c5 (Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(63,8-67,6); use=FStar.Sequence.Permutation.fst(63,8-67,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (HasType
     (Tm_refine_041184e7575ca13886758566367e44c5 @x0 @x1 @x2)
     (Tm_type (U_max U_zero U_zero)))
    :pattern
     ((HasType
       (Tm_refine_041184e7575ca13886758566367e44c5 @x0 @x1 @x2)
       (Tm_type (U_max U_zero U_zero))))
    :qid refinement_kinding_Tm_refine_041184e7575ca13886758566367e44c5))
  :named refinement_kinding_Tm_refine_041184e7575ca13886758566367e44c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(63,8-67,6); use=FStar.Sequence.Permutation.fst(63,8-67,6)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_041184e7575ca13886758566367e44c5 @x2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Sequence.Base.seq U_zero @x2)
        (FStar.Sequence.Base.seq U_zero @x2)))
      ;; def=FStar.Sequence.Permutation.fst(66,6-66,59); use=FStar.Sequence.Permutation.fst(66,6-66,59)
      (Valid
       ;; def=FStar.Sequence.Permutation.fst(66,6-66,59); use=FStar.Sequence.Permutation.fst(66,6-66,59)
       (FStar.Sequence.Base.equal
        U_zero
        @x2
        @x3
        (FStar.Sequence.Base.append
         U_zero
         @x2
         (FStar.Pervasives.Native.fst
          U_zero
          U_zero
          (FStar.Sequence.Base.seq U_zero @x2)
          (FStar.Sequence.Base.seq U_zero @x2)
          @x1)
         (FStar.Sequence.Util.cons
          U_zero
          @x2
          @x4
          (FStar.Pervasives.Native.snd
           U_zero
           U_zero
           (FStar.Sequence.Base.seq U_zero @x2)
           (FStar.Sequence.Base.seq U_zero @x2)
           @x1)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_041184e7575ca13886758566367e44c5 @x2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_041184e7575ca13886758566367e44c5))
  :named refinement_interpretation_Tm_refine_041184e7575ca13886758566367e44c5))
; haseq for Tm_refine_041184e7575ca13886758566367e44c5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(63,8-67,6); use=FStar.Sequence.Permutation.fst(63,8-67,6)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid
      (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_041184e7575ca13886758566367e44c5 @x0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       (U_max U_zero U_zero)
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Sequence.Base.seq U_zero @x0)
        (FStar.Sequence.Base.seq U_zero @x0)))))
    :pattern
     ((Valid
       (Prims.hasEq (U_max U_zero U_zero) (Tm_refine_041184e7575ca13886758566367e44c5 @x0 @x1 @x2))))
    :qid haseqTm_refine_041184e7575ca13886758566367e44c5))
  :named haseqTm_refine_041184e7575ca13886758566367e44c5))
; x: a -> s: (s: S.seq a {FStar.Sequence.Util.count x s > 0}){S.length s << S.length s}   -> Tot     (frags:       (S.seq a & S.seq a){S.equal s (S.append (fst frags) (FStar.Sequence.Util.cons x (snd frags)))}     )
(declare-fun Tm_arrow_3838018a683e2c5871ee9bbee08329a9 () Term)
; kinding_Tm_arrow_3838018a683e2c5871ee9bbee08329a9
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_3838018a683e2c5871ee9bbee08329a9 (Tm_type (U_succ U_zero)))
  :named kinding_Tm_arrow_3838018a683e2c5871ee9bbee08329a9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(62,15-78,5); use=FStar.Sequence.Permutation.fst(62,17-78,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_3838018a683e2c5871ee9bbee08329a9)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_3838018a683e2c5871ee9bbee08329a9))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_3838018a683e2c5871ee9bbee08329a9))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_3838018a683e2c5871ee9bbee08329a9))
; interpretation_Tm_arrow_3838018a683e2c5871ee9bbee08329a9
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(62,15-78,5); use=FStar.Sequence.Permutation.fst(62,17-78,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_3838018a683e2c5871ee9bbee08329a9)
     (and
      ;; def=FStar.Sequence.Permutation.fst(62,15-78,5); use=FStar.Sequence.Permutation.fst(62,17-78,5)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 Prims.eqtype)
          (HasType @x2 @x1)
          (HasType @x3 (Tm_refine_8a3f210f57bdcc0789592f9b104716b7 @x1 @x2)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3)
          (Tm_refine_041184e7575ca13886758566367e44c5 @x1 @x3 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x1) @x2) @x3))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_3838018a683e2c5871ee9bbee08329a9.1))
      (IsTotFun @x0)
      ;; def=FStar.Sequence.Permutation.fst(62,15-78,5); use=FStar.Sequence.Permutation.fst(62,17-78,5)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.eqtype) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_3838018a683e2c5871ee9bbee08329a9.2))
      ;; def=FStar.Sequence.Permutation.fst(62,15-78,5); use=FStar.Sequence.Permutation.fst(62,17-78,5)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and (HasType @x1 Prims.eqtype) (HasType @x2 @x1))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x1) @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_3838018a683e2c5871ee9bbee08329a9.3))))
    :pattern ((HasTypeZ @x0 Tm_arrow_3838018a683e2c5871ee9bbee08329a9))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_3838018a683e2c5871ee9bbee08329a9))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_3838018a683e2c5871ee9bbee08329a9))
(declare-fun FStar.Sequence.Permutation.find@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(62,8-62,12); use=FStar.Sequence.Permutation.fst(62,8-62,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (ApplyTT FStar.Sequence.Permutation.find@tok @x0) @x1) @x2)
     (FStar.Sequence.Permutation.find @x0 @x1 @x2))
    :pattern ((ApplyTT (ApplyTT (ApplyTT FStar.Sequence.Permutation.find@tok @x0) @x1) @x2))
    :qid token_correspondence_FStar.Sequence.Permutation.find))
  :named token_correspondence_FStar.Sequence.Permutation.find))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(62,8-62,12); use=FStar.Sequence.Permutation.fst(62,8-62,12)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType FStar.Sequence.Permutation.find@tok Tm_arrow_3838018a683e2c5871ee9bbee08329a9))
     ;; def=FStar.Sequence.Permutation.fst(62,8-62,12); use=FStar.Sequence.Permutation.fst(62,8-62,12)
     (forall ((@x1 Term) (@x2 Term) (@x3 Term))
      (! (=
        (ApplyTT (ApplyTT (ApplyTT FStar.Sequence.Permutation.find@tok @x1) @x2) @x3)
        (FStar.Sequence.Permutation.find @x1 @x2 @x3))
       :pattern ((FStar.Sequence.Permutation.find @x1 @x2 @x3))
       :qid function_token_typing_FStar.Sequence.Permutation.find.1)))
    :pattern ((ApplyTT @x0 FStar.Sequence.Permutation.find@tok))
    :qid function_token_typing_FStar.Sequence.Permutation.find))
  :named function_token_typing_FStar.Sequence.Permutation.find))

; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(62,8-62,12); use=FStar.Sequence.Permutation.fst(62,8-62,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.eqtype)
      (HasType @x1 @x0)
      (HasType @x2 (Tm_refine_8a3f210f57bdcc0789592f9b104716b7 @x0 @x1)))
     (HasType
      (FStar.Sequence.Permutation.find @x0 @x1 @x2)
      (Tm_refine_041184e7575ca13886758566367e44c5 @x0 @x2 @x1)))
    :pattern ((FStar.Sequence.Permutation.find @x0 @x1 @x2))
    :qid typing_FStar.Sequence.Permutation.find))
  :named typing_FStar.Sequence.Permutation.find))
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

(declare-fun Tm_refine_2c8af63e9abddab370702935453b72f8 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_2c8af63e9abddab370702935453b72f8 (Tm_type (U_max U_zero U_zero)))
  :named refinement_kinding_Tm_refine_2c8af63e9abddab370702935453b72f8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(63,8-67,6); use=FStar.Sequence.Permutation.fst(68,4-78,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_2c8af63e9abddab370702935453b72f8)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
        (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
      ;; def=FStar.Sequence.Permutation.fst(66,6-66,59); use=FStar.Sequence.Permutation.fst(68,4-78,5)
      (Valid
       ;; def=FStar.Sequence.Permutation.fst(66,6-66,59); use=FStar.Sequence.Permutation.fst(68,4-78,5)
       (FStar.Sequence.Base.equal
        U_zero
        x_9cd1733a5204f989dbb2f01d5984df93_0
        x_34c432b010d97e5389152e247575bf9d_2
        (FStar.Sequence.Base.append
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         (FStar.Pervasives.Native.fst
          U_zero
          U_zero
          (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          @x1)
         (FStar.Sequence.Util.cons
          U_zero
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_157b99e815dc43d99415725267e9c452_1
          (FStar.Pervasives.Native.snd
           U_zero
           U_zero
           (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x1)))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_2c8af63e9abddab370702935453b72f8))
    :qid refinement_interpretation_Tm_refine_2c8af63e9abddab370702935453b72f8))
  :named refinement_interpretation_Tm_refine_2c8af63e9abddab370702935453b72f8))
; haseq for Tm_refine_2c8af63e9abddab370702935453b72f8
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq (U_max U_zero U_zero) Tm_refine_2c8af63e9abddab370702935453b72f8))
   (Valid
    (Prims.hasEq
     (U_max U_zero U_zero)
     (FStar.Pervasives.Native.tuple2
      U_zero
      U_zero
      (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
      (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))))
  :named haseqTm_refine_2c8af63e9abddab370702935453b72f8))


(declare-fun Tm_refine_eb20ae9165d99cf399b14642e143a1c1 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_eb20ae9165d99cf399b14642e143a1c1 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_eb20ae9165d99cf399b14642e143a1c1))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(62,32-78,5); use=FStar.Sequence.Permutation.fst(72,21-72,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_eb20ae9165d99cf399b14642e143a1c1)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
      ;; def=FStar.Sequence.Permutation.fst(62,41-62,54); use=FStar.Sequence.Permutation.fst(72,21-72,25)
      (>
       (BoxInt_proj_0
        (FStar.Sequence.Util.count
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_157b99e815dc43d99415725267e9c452_1
         @x1))
       (BoxInt_proj_0 (BoxInt 0)))
      ;; def=FStar.Sequence.Permutation.fst(68,4-78,5); use=FStar.Sequence.Permutation.fst(72,21-72,25)
      ;; def=FStar.Sequence.Permutation.fst(68,4-78,5); use=FStar.Sequence.Permutation.fst(72,21-72,25)
      (Valid
       ;; def=FStar.Sequence.Permutation.fst(68,4-78,5); use=FStar.Sequence.Permutation.fst(72,21-72,25)
       (Prims.precedes
        U_zero
        U_zero
        Prims.nat
        Prims.nat
        (FStar.Sequence.Base.length U_zero x_9cd1733a5204f989dbb2f01d5984df93_0 @x1)
        (FStar.Sequence.Base.length
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_34c432b010d97e5389152e247575bf9d_2)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_eb20ae9165d99cf399b14642e143a1c1))
    :qid refinement_interpretation_Tm_refine_eb20ae9165d99cf399b14642e143a1c1))
  :named refinement_interpretation_Tm_refine_eb20ae9165d99cf399b14642e143a1c1))
; haseq for Tm_refine_eb20ae9165d99cf399b14642e143a1c1
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_eb20ae9165d99cf399b14642e143a1c1))
   (Valid (Prims.hasEq U_zero (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))))
  :named haseqTm_refine_eb20ae9165d99cf399b14642e143a1c1))
(declare-fun Tm_refine_58a8b2d5d7bde63c12b82974347d406b () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_58a8b2d5d7bde63c12b82974347d406b (Tm_type (U_max U_zero U_zero)))
  :named refinement_kinding_Tm_refine_58a8b2d5d7bde63c12b82974347d406b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(63,8-67,6); use=FStar.Sequence.Permutation.fst(72,21-72,25)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_58a8b2d5d7bde63c12b82974347d406b)
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Pervasives.Native.tuple2
        U_zero
        U_zero
        (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
        (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
      ;; def=FStar.Sequence.Permutation.fst(66,6-66,59); use=FStar.Sequence.Permutation.fst(72,21-72,25)
      (Valid
       ;; def=FStar.Sequence.Permutation.fst(66,6-66,59); use=FStar.Sequence.Permutation.fst(72,21-72,25)
       (FStar.Sequence.Base.equal
        U_zero
        x_9cd1733a5204f989dbb2f01d5984df93_0
        (FStar.Sequence.Util.tail
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         x_34c432b010d97e5389152e247575bf9d_2)
        (FStar.Sequence.Base.append
         U_zero
         x_9cd1733a5204f989dbb2f01d5984df93_0
         (FStar.Pervasives.Native.fst
          U_zero
          U_zero
          (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
          @x1)
         (FStar.Sequence.Util.cons
          U_zero
          x_9cd1733a5204f989dbb2f01d5984df93_0
          x_157b99e815dc43d99415725267e9c452_1
          (FStar.Pervasives.Native.snd
           U_zero
           U_zero
           (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
           @x1)))))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_58a8b2d5d7bde63c12b82974347d406b))
    :qid refinement_interpretation_Tm_refine_58a8b2d5d7bde63c12b82974347d406b))
  :named refinement_interpretation_Tm_refine_58a8b2d5d7bde63c12b82974347d406b))
; haseq for Tm_refine_58a8b2d5d7bde63c12b82974347d406b
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq (U_max U_zero U_zero) Tm_refine_58a8b2d5d7bde63c12b82974347d406b))
   (Valid
    (Prims.hasEq
     (U_max U_zero U_zero)
     (FStar.Pervasives.Native.tuple2
      U_zero
      U_zero
      (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
      (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))))
  :named haseqTm_refine_58a8b2d5d7bde63c12b82974347d406b))






; y: a -> bool
(declare-fun Tm_arrow_7326250d08c73a7388961066f97746aa () Term)
; kinding_Tm_arrow_7326250d08c73a7388961066f97746aa
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_7326250d08c73a7388961066f97746aa (Tm_type U_zero))
  :named kinding_Tm_arrow_7326250d08c73a7388961066f97746aa))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(62,15-62,16); use=FStar.Sequence.Permutation.fst(68,36-68,37)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_7326250d08c73a7388961066f97746aa)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_7326250d08c73a7388961066f97746aa))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_7326250d08c73a7388961066f97746aa))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_7326250d08c73a7388961066f97746aa))
; interpretation_Tm_arrow_7326250d08c73a7388961066f97746aa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(62,15-62,16); use=FStar.Sequence.Permutation.fst(68,36-68,37)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_7326250d08c73a7388961066f97746aa)
     (and
      ;; def=FStar.Sequence.Permutation.fst(62,15-62,16); use=FStar.Sequence.Permutation.fst(68,36-68,37)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
         (HasType (ApplyTT @x0 @x1) Prims.bool))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_7326250d08c73a7388961066f97746aa.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_7326250d08c73a7388961066f97746aa))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_7326250d08c73a7388961066f97746aa))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_7326250d08c73a7388961066f97746aa))
(declare-fun Tm_abs_5d02946074498d9d903cdbc4cf985744 (Term) Term)
; typing_Tm_abs_5d02946074498d9d903cdbc4cf985744
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,64-67,69); use=FStar.Sequence.Util.fst(67,64-67,69)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_5d02946074498d9d903cdbc4cf985744 @x0)
     Tm_arrow_7326250d08c73a7388961066f97746aa)
    :pattern ((Tm_abs_5d02946074498d9d903cdbc4cf985744 @x0))
    :qid typing_Tm_abs_5d02946074498d9d903cdbc4cf985744))
  :named typing_Tm_abs_5d02946074498d9d903cdbc4cf985744))
; interpretation_Tm_abs_5d02946074498d9d903cdbc4cf985744
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,64-67,69); use=FStar.Sequence.Util.fst(67,64-67,69)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (Tm_abs_5d02946074498d9d903cdbc4cf985744 @x1) @x0)
     (Prims.op_Equality x_9cd1733a5204f989dbb2f01d5984df93_0 @x1 @x0))
    :pattern ((ApplyTT (Tm_abs_5d02946074498d9d903cdbc4cf985744 @x1) @x0))
    :qid interpretation_Tm_abs_5d02946074498d9d903cdbc4cf985744))
  :named interpretation_Tm_abs_5d02946074498d9d903cdbc4cf985744))
; x: a -> s: S.seq a -> nat
(declare-fun Tm_arrow_581034cbfe2f87b3d16c581877c2230d () Term)
; kinding_Tm_arrow_581034cbfe2f87b3d16c581877c2230d
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_581034cbfe2f87b3d16c581877c2230d (Tm_type U_zero))
  :named kinding_Tm_arrow_581034cbfe2f87b3d16c581877c2230d))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_581034cbfe2f87b3d16c581877c2230d)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_581034cbfe2f87b3d16c581877c2230d))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_581034cbfe2f87b3d16c581877c2230d))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_581034cbfe2f87b3d16c581877c2230d))
; interpretation_Tm_arrow_581034cbfe2f87b3d16c581877c2230d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_581034cbfe2f87b3d16c581877c2230d)
     (and
      ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
      (forall ((@x1 Term) (@x2 Term))
       (! (implies
         (and
          (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0)
          (HasType @x2 (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
         (HasType (ApplyTT (ApplyTT @x0 @x1) @x2) Prims.nat))
        :pattern ((ApplyTT (ApplyTT @x0 @x1) @x2))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_581034cbfe2f87b3d16c581877c2230d.1))
      (IsTotFun @x0)
      ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 x_9cd1733a5204f989dbb2f01d5984df93_0) (IsTotFun (ApplyTT @x0 @x1)))
        :pattern ((ApplyTT @x0 @x1))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_581034cbfe2f87b3d16c581877c2230d.2))))
    :pattern ((HasTypeZ @x0 Tm_arrow_581034cbfe2f87b3d16c581877c2230d))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_581034cbfe2f87b3d16c581877c2230d))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_581034cbfe2f87b3d16c581877c2230d))
(declare-fun Tm_abs_84d2296593786592bc0ad1e9ee552c51 () Term)
; typing_Tm_abs_84d2296593786592bc0ad1e9ee552c51
;;; Fact-ids: 
(assert
 (! (HasType Tm_abs_84d2296593786592bc0ad1e9ee552c51 Tm_arrow_581034cbfe2f87b3d16c581877c2230d)
  :named typing_Tm_abs_84d2296593786592bc0ad1e9ee552c51))
; interpretation_Tm_abs_84d2296593786592bc0ad1e9ee552c51
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,40-67,72); use=FStar.Sequence.Util.fst(67,40-67,72)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (ApplyTT (ApplyTT Tm_abs_84d2296593786592bc0ad1e9ee552c51 @x0) @x1)
     (FStar.Sequence.Util.count_matches
      U_zero
      x_9cd1733a5204f989dbb2f01d5984df93_0
      (Tm_abs_5d02946074498d9d903cdbc4cf985744 @x0)
      @x1))
    :pattern ((ApplyTT (ApplyTT Tm_abs_84d2296593786592bc0ad1e9ee552c51 @x0) @x1))
    :qid interpretation_Tm_abs_84d2296593786592bc0ad1e9ee552c51))
  :named interpretation_Tm_abs_84d2296593786592bc0ad1e9ee552c51))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.Sequence.Util.count@tok))
  :named @kick_partial_app_6d573339d6a9f3bfd488c205717b0f7c))
; Encoding query formula : forall (pure_result: Prims.unit).
;   (fun x s -> FStar.Sequence.Util.count_matches (fun y -> x = y) s) == FStar.Sequence.Util.count ==>
;   (FStar.Sequence.Util.count x s > 0 ==> FStar.Sequence.Base.length s > 0) /\
;   (forall (any_result: s: FStar.Sequence.Base.seq a {FStar.Sequence.Util.count x s > 0}).
;       s == any_result ==>
;       (forall (any_result: a).
;           FStar.Sequence.Util.head s == any_result ==>
;           (forall (any_result: Prims.bool).
;               FStar.Sequence.Util.head s = x == any_result ==>
;               (forall (k:
;                   Prims.pure_post (frags:
;                       (FStar.Sequence.Base.seq a & FStar.Sequence.Base.seq a)
;                         { FStar.Sequence.Base.equal s
;                             (FStar.Sequence.Base.append (FStar.Pervasives.Native.fst frags)
;                                 (FStar.Sequence.Util.cons x (FStar.Pervasives.Native.snd frags))) }))
;                 .
;                   (forall (x:
;                       frags:
;                       (FStar.Sequence.Base.seq a & FStar.Sequence.Base.seq a)
;                         { FStar.Sequence.Base.equal s
;                             (FStar.Sequence.Base.append (FStar.Pervasives.Native.fst frags)
;                                 (FStar.Sequence.Util.cons x (FStar.Pervasives.Native.snd frags))) })
;                     .
;                       {:pattern Prims.guard_free (k x)}
;                       k x) ==>
;                   (FStar.Sequence.Util.head s = x == true ==>
;                     (FStar.Sequence.Util.count x s > 0 ==> FStar.Sequence.Base.length s > 0) /\
;                     (forall (any_result:
;                         s: FStar.Sequence.Base.seq a {FStar.Sequence.Util.count x s > 0}).
;                         s == any_result ==>
;                         (forall (any_result: FStar.Sequence.Base.seq a).
;                             FStar.Sequence.Util.tail s == any_result ==>
;                             (forall (any_result:
;                                 FStar.Sequence.Base.seq a & FStar.Sequence.Base.seq a).
;                                 (FStar.Sequence.Base.empty,
;                                 FStar.Sequence.Util.tail s) ==
;                                 any_result ==>
;                                 FStar.Sequence.Base.equal s
;                                   (FStar.Sequence.Base.append (FStar.Pervasives.Native.fst (FStar.Sequence.Base.empty,
;                                           FStar.Sequence.Util.tail s))
;                                       (FStar.Sequence.Util.cons x
;                                           (FStar.Pervasives.Native.snd (FStar.Sequence.Base.empty,
;                                               FStar.Sequence.Util.tail s)))))))) /\
;                   (~(FStar.Sequence.Util.head s = x = true) ==>
;                     (forall (b: Prims.bool).
;                         FStar.Sequence.Util.head s = x == b ==>
;                         (forall (frags: FStar.Sequence.Base.seq a & FStar.Sequence.Base.seq a)
;                             (b: FStar.Sequence.Base.seq a).
;                             FStar.Sequence.Base.append (FStar.Pervasives.Native.fst frags)
;                               (FStar.Pervasives.Native.snd frags) ==
;                             b ==>
;                             (forall (b: Prims.nat).
;                                 FStar.Sequence.Base.length (FStar.Pervasives.Native.fst frags) == b ==>
;                                 FStar.Sequence.Util.count x s > 0 ==>
;                                 FStar.Sequence.Base.length s > 0)) /\
;                         (FStar.Sequence.Util.count x s > 0 ==> FStar.Sequence.Base.length s > 0) /\
;                         (forall (any_result:
;                             s: FStar.Sequence.Base.seq a {FStar.Sequence.Util.count x s > 0}).
;                             s == any_result ==>
;                             (forall (any_result: FStar.Sequence.Base.seq a).
;                                 FStar.Sequence.Util.tail s == any_result ==>
;                                 FStar.Sequence.Util.count x (FStar.Sequence.Util.tail s) > 0 /\
;                                 FStar.Sequence.Base.length (FStar.Sequence.Util.tail s) <<
;                                 FStar.Sequence.Base.length s /\
;                                 (forall (return_val:
;                                     s:
;                                     (s:
;                                       FStar.Sequence.Base.seq a {FStar.Sequence.Util.count x s > 0})
;                                       {FStar.Sequence.Base.length s << FStar.Sequence.Base.length s})
;                                   .
;                                     return_val == FStar.Sequence.Util.tail s ==>
;                                     FStar.Sequence.Util.tail s == return_val ==>
;                                     (forall (any_result:
;                                         frags:
;                                         (FStar.Sequence.Base.seq a & FStar.Sequence.Base.seq a)
;                                           { FStar.Sequence.Base.equal (FStar.Sequence.Util.tail s)
;                                               (FStar.Sequence.Base.append (FStar.Pervasives.Native.fst
;                                                       frags)
;                                                   (FStar.Sequence.Util.cons x
;                                                       (FStar.Pervasives.Native.snd frags))) }).
;                                         FStar.Sequence.Permutation.find x
;                                           (FStar.Sequence.Util.tail s) ==
;                                         any_result ==>
;                                         (forall (return_val:
;                                             frags:
;                                             (FStar.Sequence.Base.seq a & FStar.Sequence.Base.seq a)
;                                               { FStar.Sequence.Base.equal (FStar.Sequence.Util.tail s
;                                                     )
;                                                   (FStar.Sequence.Base.append (FStar.Pervasives.Native.fst
;                                                           frags)
;                                                       (FStar.Sequence.Util.cons x
;                                                           (FStar.Pervasives.Native.snd frags))) }).
;                                             return_val ==
;                                             FStar.Sequence.Permutation.find x
;                                               (FStar.Sequence.Util.tail s) ==>
;                                             FStar.Sequence.Permutation.find x
;                                               (FStar.Sequence.Util.tail s) ==
;                                             return_val ==>
;                                             (forall (b: FStar.Sequence.Base.seq a)
;                                                 (b: FStar.Sequence.Base.seq a).
;                                                 return_val == (b, b) ==>
;                                                 (FStar.Sequence.Util.count x s > 0 ==>
;                                                   FStar.Sequence.Base.length s > 0) /\
;                                                 (forall (any_result:
;                                                     s:
;                                                     FStar.Sequence.Base.seq a
;                                                       {FStar.Sequence.Util.count x s > 0}).
;                                                     s == any_result ==>
;                                                     (forall (any_result: FStar.Sequence.Base.seq a).
;                                                         FStar.Sequence.Util.tail s == any_result ==>
;                                                         (forall (any_result: Prims.prop).
;                                                             FStar.Sequence.Base.equal (FStar.Sequence.Util.tail
;                                                                   s)
;                                                               (FStar.Sequence.Base.append b
;                                                                   (FStar.Sequence.Util.cons x b)) ==
;                                                             any_result ==>
;                                                             FStar.Sequence.Base.equal (FStar.Sequence.Util.tail
;                                                                   s)
;                                                               (FStar.Sequence.Base.append b
;                                                                   (FStar.Sequence.Util.cons x b)) /\
;                                                             (forall (pure_result: Prims.unit).
;                                                                 FStar.Sequence.Base.equal (FStar.Sequence.Util.tail
;                                                                       s)
;                                                                   (FStar.Sequence.Base.append b
;                                                                       (FStar.Sequence.Util.cons x b)
;                                                                   ) ==>
;                                                                 (FStar.Sequence.Util.count x s > 0 ==>
;                                                                   FStar.Sequence.Base.length s > 0) /\
;                                                                 (forall (any_result:
;                                                                     s:
;                                                                     FStar.Sequence.Base.seq a
;                                                                       { FStar.Sequence.Util.count x
;                                                                           s >
;                                                                         0 }).
;                                                                     s == any_result ==>
;                                                                     (forall (any_result: a).
;                                                                         FStar.Sequence.Util.head s ==
;                                                                         any_result ==>
;                                                                         (FStar.Sequence.Util.count x
;                                                                             s >
;                                                                           0 ==>
;                                                                           FStar.Sequence.Base.length
;                                                                             s >
;                                                                           0) /\
;                                                                         (forall (any_result:
;                                                                             s:
;                                                                             FStar.Sequence.Base.seq a
; 
;                                                                               { FStar.Sequence.Util.count
;                                                                                   x
;                                                                                   s >
;                                                                                 0 }).
;                                                                             s == any_result ==>
;                                                                             (forall (any_result:
;                                                                                 FStar.Sequence.Base.seq
;                                                                                   a).
;                                                                                 FStar.Sequence.Util.tail
;                                                                                   s ==
;                                                                                 any_result ==>
;                                                                                 (forall (any_result:
;                                                                                     FStar.Sequence.Base.seq
;                                                                                       a).
;                                                                                     FStar.Sequence.Util.cons
;                                                                                       (FStar.Sequence.Util.head
;                                                                                           s)
;                                                                                       (FStar.Sequence.Util.tail
;                                                                                           s) ==
;                                                                                     any_result ==>
;                                                                                     (forall (any_result:
;                                                                                         Prims.prop).
;                                                                                         FStar.Sequence.Base.equal
;                                                                                           s
;                                                                                           (FStar.Sequence.Util.cons
;                                                                                               (FStar.Sequence.Util.head
;                                                                                                   s)
;                                                                                               (FStar.Sequence.Util.tail
;                                                                                                   s)
;                                                                                           ) ==
;                                                                                         any_result ==>
;                                                                                         FStar.Sequence.Base.equal
;                                                                                           s
;                                                                                           (FStar.Sequence.Util.cons
;                                                                                               (FStar.Sequence.Util.head
;                                                                                                   s)
;                                                                                               (FStar.Sequence.Util.tail
;                                                                                                   s)
;                                                                                           ) /\
;                                                                                         (forall (pure_result:
;                                                                                             Prims.unit)
;                                                                                           .
;                                                                                             FStar.Sequence.Base.equal
;                                                                                               s
;                                                                                               (FStar.Sequence.Util.cons
;                                                                                                   (FStar.Sequence.Util.head
;                                                                                                       s
; 
;                                                                                                   )
;                                                                                                   (FStar.Sequence.Util.tail
;                                                                                                       s
; 
;                                                                                                   )) ==>
;                                                                                             (FStar.Sequence.Util.count
;                                                                                                 x
;                                                                                                 s >
;                                                                                               0 ==>
;                                                                                               FStar.Sequence.Base.length
;                                                                                                 s >
;                                                                                               0) /\
;                                                                                             (forall (any_result:
;                                                                                                 s:
;                                                                                                 FStar.Sequence.Base.seq
;                                                                                                   a
;                                                                                                   { FStar.Sequence.Util.count
;                                                                                                       x
;                                                                                                       s
;                                                                                                      >
;                                                                                                     0
;                                                                                                   })
;                                                                                               .
;                                                                                                 s ==
;                                                                                                 any_result ==>
;                                                                                                 (forall
;                                                                                                     (any_result:
;                                                                                                     a)
;                                                                                                   .
;                                                                                                     FStar.Sequence.Util.head
;                                                                                                       s
;                                                                                                      ==
;                                                                                                     any_result ==>
;                                                                                                     (
;                                                                                                       forall
;                                                                                                         (any_result:
;                                                                                                         FStar.Sequence.Base.seq
;                                                                                                           a
;                                                                                                         )
;                                                                                                       .
;                                                                                                         FStar.Sequence.Util.cons
;                                                                                                           (
;                                                                                                             FStar.Sequence.Util.head
;                                                                                                               s
; 
;                                                                                                           )
;                                                                                                           b
;                                                                                                          ==
;                                                                                                         any_result ==>
;                                                                                                         (
;                                                                                                           forall
;                                                                                                             (any_result:
;                                                                                                             FStar.Sequence.Base.seq
;                                                                                                               a
;                                                                                                              &
;                                                                                                             FStar.Sequence.Base.seq
;                                                                                                               a
;                                                                                                             )
;                                                                                                           .
;                                                                                                             (FStar.Sequence.Util.cons
;                                                                                                               (
;                                                                                                                 FStar.Sequence.Util.head
;                                                                                                                   s
; 
;                                                                                                               )
;                                                                                                               b
;                                                                                                             ,
;                                                                                                             b) ==
;                                                                                                             any_result ==>
;                                                                                                             FStar.Sequence.Base.equal
;                                                                                                               s
;                                                                                                               (
;                                                                                                                 FStar.Sequence.Base.append
;                                                                                                                   (
;                                                                                                                     FStar.Pervasives.Native.fst
;                                                                                                                       (FStar.Sequence.Util.cons
;                                                                                                                         (
;                                                                                                                           FStar.Sequence.Util.head
;                                                                                                                             s
; 
;                                                                                                                         )
;                                                                                                                         b
;                                                                                                                       ,
;                                                                                                                       b)
; 
;                                                                                                                   )
;                                                                                                                   (
;                                                                                                                     FStar.Sequence.Util.cons
;                                                                                                                       x
;                                                                                                                       (
;                                                                                                                         FStar.Pervasives.Native.snd
;                                                                                                                           (FStar.Sequence.Util.cons
;                                                                                                                             (
;                                                                                                                               FStar.Sequence.Util.head
;                                                                                                                                 s
; 
;                                                                                                                             )
;                                                                                                                             b
;                                                                                                                           ,
;                                                                                                                           b)
; 
;                                                                                                                       )
; 
;                                                                                                                   )
; 
;                                                                                                               )
; 
;                                                                                                         )
;                                                                                                     )
;                                                                                                 ))))
;                                                                                 ))))))))))))))))))))
;   )
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec find’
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
   ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(68,4-68,17)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 Prims.unit)
       ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Sequence.Permutation.fst(68,4-68,17)
       (=
        Tm_abs_84d2296593786592bc0ad1e9ee552c51
        (ApplyTT FStar.Sequence.Util.count@tok x_9cd1733a5204f989dbb2f01d5984df93_0)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.Sequence.Permutation.fst(68,4-78,5)
      (and
       (implies
        ;; def=FStar.Sequence.Permutation.fst(62,41-62,54); use=FStar.Sequence.Permutation.fst(69,12-69,13)
        (>
         (BoxInt_proj_0
          (FStar.Sequence.Util.count
           x_9cd1733a5204f989dbb2f01d5984df93_0
           x_157b99e815dc43d99415725267e9c452_1
           x_34c432b010d97e5389152e247575bf9d_2))
         (BoxInt_proj_0 (BoxInt 0)))
        ;; def=FStar.Sequence.Util.fst(32,21-32,33); use=FStar.Sequence.Permutation.fst(69,12-69,13)
        (or
         label_1
         ;; def=FStar.Sequence.Util.fst(32,21-32,33); use=FStar.Sequence.Permutation.fst(69,12-69,13)
         (>
          (BoxInt_proj_0
           (FStar.Sequence.Base.length
            U_zero
            x_9cd1733a5204f989dbb2f01d5984df93_0
            x_34c432b010d97e5389152e247575bf9d_2))
          (BoxInt_proj_0 (BoxInt 0)))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 Tm_refine_216ab7ea67c2528ed549ada878899da7)
           ;; def=FStar.Sequence.Util.fst(32,13-32,14); use=FStar.Sequence.Permutation.fst(68,4-78,5)
           (= x_34c432b010d97e5389152e247575bf9d_2 @x1))
          ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
          (forall ((@x2 Term))
           (! (implies
             (and
              (HasType @x2 x_9cd1733a5204f989dbb2f01d5984df93_0)
              ;; def=FStar.Sequence.Permutation.fst(68,4-78,5); use=FStar.Sequence.Permutation.fst(68,4-78,5)
              (=
               (FStar.Sequence.Util.head
                U_zero
                x_9cd1733a5204f989dbb2f01d5984df93_0
                x_34c432b010d97e5389152e247575bf9d_2)
               @x2))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 Prims.bool)
                 ;; def=FStar.Sequence.Permutation.fst(69,7-69,17); use=FStar.Sequence.Permutation.fst(69,7-69,17)
                 (=
                  (Prims.op_Equality
                   x_9cd1733a5204f989dbb2f01d5984df93_0
                   (FStar.Sequence.Util.head
                    U_zero
                    x_9cd1733a5204f989dbb2f01d5984df93_0
                    x_34c432b010d97e5389152e247575bf9d_2)
                   x_157b99e815dc43d99415725267e9c452_1)
                  @x3))
                (forall ((@x4 Term))
                 (! (implies
                   (and
                    (HasType @x4 (Prims.pure_post U_zero Tm_refine_2c8af63e9abddab370702935453b72f8))
                    ;; def=Prims.fst(368,29-368,90); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                    (forall ((@x5 Term))
                     (! ;; def=Prims.fst(368,86-368,89); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                      (Valid
                       ;; def=Prims.fst(368,86-368,89); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                       (ApplyTT @x4 @x5))
                      :pattern ((ApplyTT @x4 @x5))
                      :qid @query.5)))
                   ;; def=Prims.fst(355,2-355,39); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                   (and
                    (implies
                     ;; def=FStar.Sequence.Permutation.fst(69,7-69,17); use=FStar.Sequence.Permutation.fst(69,7-69,17)
                     (=
                      (Prims.op_Equality
                       x_9cd1733a5204f989dbb2f01d5984df93_0
                       (FStar.Sequence.Util.head
                        U_zero
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        x_34c432b010d97e5389152e247575bf9d_2)
                       x_157b99e815dc43d99415725267e9c452_1)
                      (BoxBool true))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                     (and
                      (implies
                       ;; def=FStar.Sequence.Permutation.fst(62,41-62,54); use=FStar.Sequence.Permutation.fst(70,23-70,24)
                       (>
                        (BoxInt_proj_0
                         (FStar.Sequence.Util.count
                          x_9cd1733a5204f989dbb2f01d5984df93_0
                          x_157b99e815dc43d99415725267e9c452_1
                          x_34c432b010d97e5389152e247575bf9d_2))
                        (BoxInt_proj_0 (BoxInt 0)))
                       ;; def=FStar.Sequence.Util.fst(34,21-34,33); use=FStar.Sequence.Permutation.fst(70,23-70,24)
                       (or
                        label_2
                        ;; def=FStar.Sequence.Util.fst(34,21-34,33); use=FStar.Sequence.Permutation.fst(70,23-70,24)
                        (>
                         (BoxInt_proj_0
                          (FStar.Sequence.Base.length
                           U_zero
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           x_34c432b010d97e5389152e247575bf9d_2))
                         (BoxInt_proj_0 (BoxInt 0)))))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType @x5 Tm_refine_216ab7ea67c2528ed549ada878899da7)
                          ;; def=FStar.Sequence.Util.fst(34,13-34,14); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                          (= x_34c432b010d97e5389152e247575bf9d_2 @x5))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType
                              @x6
                              (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                             ;; def=FStar.Pervasives.Native.fst(54,43-54,45); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                             (=
                              (FStar.Sequence.Util.tail
                               U_zero
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               x_34c432b010d97e5389152e247575bf9d_2)
                              @x6))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x7
                                 (FStar.Pervasives.Native.tuple2
                                  U_zero
                                  U_zero
                                  (FStar.Sequence.Base.seq
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0)
                                  (FStar.Sequence.Base.seq
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0)))
                                ;; def=FStar.Sequence.Permutation.fst(63,8-70,16); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                (=
                                 (FStar.Pervasives.Native.Mktuple2
                                  U_zero
                                  U_zero
                                  (FStar.Sequence.Base.seq
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0)
                                  (FStar.Sequence.Base.seq
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0)
                                  (FStar.Sequence.Base.empty
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0)
                                  (FStar.Sequence.Util.tail
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_34c432b010d97e5389152e247575bf9d_2))
                                 @x7))
                               ;; def=FStar.Sequence.Permutation.fst(66,6-66,59); use=FStar.Sequence.Permutation.fst(70,9-70,16)
                               (or
                                label_3
                                ;; def=FStar.Sequence.Permutation.fst(66,6-66,59); use=FStar.Sequence.Permutation.fst(70,9-70,16)
                                (Valid
                                 ;; def=FStar.Sequence.Permutation.fst(66,6-66,59); use=FStar.Sequence.Permutation.fst(70,9-70,16)
                                 (FStar.Sequence.Base.equal
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_34c432b010d97e5389152e247575bf9d_2
                                  (FStar.Sequence.Base.append
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   (FStar.Pervasives.Native.fst
                                    U_zero
                                    U_zero
                                    (FStar.Sequence.Base.seq
                                     U_zero
                                     x_9cd1733a5204f989dbb2f01d5984df93_0)
                                    (FStar.Sequence.Base.seq
                                     U_zero
                                     x_9cd1733a5204f989dbb2f01d5984df93_0)
                                    (FStar.Pervasives.Native.Mktuple2
                                     U_zero
                                     U_zero
                                     (FStar.Sequence.Base.seq
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                     (FStar.Sequence.Base.seq
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                     (FStar.Sequence.Base.empty
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                     (FStar.Sequence.Util.tail
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_34c432b010d97e5389152e247575bf9d_2)))
                                   (FStar.Sequence.Util.cons
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_157b99e815dc43d99415725267e9c452_1
                                    (FStar.Pervasives.Native.snd
                                     U_zero
                                     U_zero
                                     (FStar.Sequence.Base.seq
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                     (FStar.Sequence.Base.seq
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                     (FStar.Pervasives.Native.Mktuple2
                                      U_zero
                                      U_zero
                                      (FStar.Sequence.Base.seq
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0)
                                      (FStar.Sequence.Base.seq
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0)
                                      (FStar.Sequence.Base.empty
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0)
                                      (FStar.Sequence.Util.tail
                                       U_zero
                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                       x_34c432b010d97e5389152e247575bf9d_2)))))))))
                              :qid @query.8)))
                           :qid @query.7)))
                        :qid @query.6))))
                    (implies
                     ;; def=Prims.fst(355,19-355,21); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                     (not
                      ;; def=FStar.Sequence.Permutation.fst(69,7-69,17); use=FStar.Sequence.Permutation.fst(69,7-69,17)
                      (=
                       (Prims.op_Equality
                        x_9cd1733a5204f989dbb2f01d5984df93_0
                        (FStar.Sequence.Util.head
                         U_zero
                         x_9cd1733a5204f989dbb2f01d5984df93_0
                         x_34c432b010d97e5389152e247575bf9d_2)
                        x_157b99e815dc43d99415725267e9c452_1)
                       (BoxBool true)))
                     ;; def=Prims.fst(381,28-381,49); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.bool)
                         ;; def=FStar.Sequence.Permutation.fst(69,7-78,5); use=FStar.Sequence.Permutation.fst(69,7-78,5)
                         (=
                          (Prims.op_Equality
                           x_9cd1733a5204f989dbb2f01d5984df93_0
                           (FStar.Sequence.Util.head
                            U_zero
                            x_9cd1733a5204f989dbb2f01d5984df93_0
                            x_34c432b010d97e5389152e247575bf9d_2)
                           x_157b99e815dc43d99415725267e9c452_1)
                          @x5))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                        (and
                         ;; def=FStar.Sequence.Permutation.fst(71,9-78,5); use=FStar.Sequence.Permutation.fst(71,9-78,5)
                         (forall ((@x6 Term) (@x7 Term))
                          (! (implies
                            (and
                             (HasType
                              @x6
                              (FStar.Pervasives.Native.tuple2
                               U_zero
                               U_zero
                               (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                               (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)))
                             (HasType
                              @x7
                              (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0))
                             ;; def=FStar.Sequence.Permutation.fst(64,10-64,47); use=FStar.Sequence.Permutation.fst(72,21-72,25)
                             (=
                              (FStar.Sequence.Base.append
                               U_zero
                               x_9cd1733a5204f989dbb2f01d5984df93_0
                               (FStar.Pervasives.Native.fst
                                U_zero
                                U_zero
                                (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                @x6)
                               (FStar.Pervasives.Native.snd
                                U_zero
                                U_zero
                                (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                (FStar.Sequence.Base.seq U_zero x_9cd1733a5204f989dbb2f01d5984df93_0)
                                @x6))
                              @x7))
                            ;; def=Prims.fst(381,28-381,49); use=FStar.Sequence.Permutation.fst(72,21-72,25)
                            (forall ((@x8 Term))
                             (! (implies
                               (and
                                (HasType @x8 Prims.nat)
                                ;; def=FStar.Sequence.Permutation.fst(65,10-65,34); use=FStar.Sequence.Permutation.fst(72,21-72,25)
                                (=
                                 (FStar.Sequence.Base.length
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  (FStar.Pervasives.Native.fst
                                   U_zero
                                   U_zero
                                   (FStar.Sequence.Base.seq
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0)
                                   (FStar.Sequence.Base.seq
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0)
                                   @x6))
                                 @x8)
                                ;; def=FStar.Sequence.Permutation.fst(62,41-62,54); use=FStar.Sequence.Permutation.fst(72,21-72,25)
                                (>
                                 (BoxInt_proj_0
                                  (FStar.Sequence.Util.count
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_157b99e815dc43d99415725267e9c452_1
                                   x_34c432b010d97e5389152e247575bf9d_2))
                                 (BoxInt_proj_0 (BoxInt 0))))
                               ;; def=FStar.Sequence.Util.fst(34,21-34,33); use=FStar.Sequence.Permutation.fst(72,34-72,35)
                               (or
                                label_4
                                ;; def=FStar.Sequence.Util.fst(34,21-34,33); use=FStar.Sequence.Permutation.fst(72,21-72,25)
                                (>
                                 (BoxInt_proj_0
                                  (FStar.Sequence.Base.length
                                   U_zero
                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                   x_34c432b010d97e5389152e247575bf9d_2))
                                 (BoxInt_proj_0 (BoxInt 0)))))
                              :qid @query.11)))
                           :qid @query.10))
                         (implies
                          ;; def=FStar.Sequence.Permutation.fst(62,41-62,54); use=FStar.Sequence.Permutation.fst(72,34-72,35)
                          (>
                           (BoxInt_proj_0
                            (FStar.Sequence.Util.count
                             x_9cd1733a5204f989dbb2f01d5984df93_0
                             x_157b99e815dc43d99415725267e9c452_1
                             x_34c432b010d97e5389152e247575bf9d_2))
                           (BoxInt_proj_0 (BoxInt 0)))
                          ;; def=FStar.Sequence.Util.fst(34,21-34,33); use=FStar.Sequence.Permutation.fst(72,34-72,35)
                          (or
                           label_5
                           ;; def=FStar.Sequence.Util.fst(34,21-34,33); use=FStar.Sequence.Permutation.fst(72,34-72,35)
                           (>
                            (BoxInt_proj_0
                             (FStar.Sequence.Base.length
                              U_zero
                              x_9cd1733a5204f989dbb2f01d5984df93_0
                              x_34c432b010d97e5389152e247575bf9d_2))
                            (BoxInt_proj_0 (BoxInt 0)))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Tm_refine_216ab7ea67c2528ed549ada878899da7)
                             ;; def=FStar.Sequence.Util.fst(34,13-34,14); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                             (= x_34c432b010d97e5389152e247575bf9d_2 @x6))
                            ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x7
                                 (FStar.Sequence.Base.seq
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0))
                                ;; def=FStar.Sequence.Permutation.fst(62,32-78,5); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                (=
                                 (FStar.Sequence.Util.tail
                                  U_zero
                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                  x_34c432b010d97e5389152e247575bf9d_2)
                                 @x7))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                               (and
                                ;; def=FStar.Sequence.Permutation.fst(62,41-62,54); use=FStar.Sequence.Permutation.fst(72,28-72,36)
                                (or
                                 label_6
                                 ;; def=FStar.Sequence.Permutation.fst(62,41-62,54); use=FStar.Sequence.Permutation.fst(72,28-72,36)
                                 (>
                                  (BoxInt_proj_0
                                   (FStar.Sequence.Util.count
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_157b99e815dc43d99415725267e9c452_1
                                    (FStar.Sequence.Util.tail
                                     U_zero
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_34c432b010d97e5389152e247575bf9d_2)))
                                  (BoxInt_proj_0 (BoxInt 0))))
                                ;; def=FStar.Sequence.Permutation.fst(68,4-78,5); use=FStar.Sequence.Permutation.fst(72,28-72,36)
                                (or
                                 label_7
                                 ;; def=FStar.Sequence.Permutation.fst(68,4-78,5); use=FStar.Sequence.Permutation.fst(72,28-72,36)
                                 (Valid
                                  ;; def=FStar.Sequence.Permutation.fst(68,4-78,5); use=FStar.Sequence.Permutation.fst(72,28-72,36)
                                  (Prims.precedes
                                   U_zero
                                   U_zero
                                   Prims.nat
                                   Prims.nat
                                   (FStar.Sequence.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    (FStar.Sequence.Util.tail
                                     U_zero
                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                     x_34c432b010d97e5389152e247575bf9d_2))
                                   (FStar.Sequence.Base.length
                                    U_zero
                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                    x_34c432b010d97e5389152e247575bf9d_2))))
                                ;; def=Prims.fst(322,2-322,58); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType @x8 Tm_refine_eb20ae9165d99cf399b14642e143a1c1)
                                    ;; def=Prims.fst(322,26-322,41); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                    (=
                                     @x8
                                     (FStar.Sequence.Util.tail
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_34c432b010d97e5389152e247575bf9d_2))
                                    ;; def=FStar.Sequence.Permutation.fst(62,32-72,36); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                    (=
                                     (FStar.Sequence.Util.tail
                                      U_zero
                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                      x_34c432b010d97e5389152e247575bf9d_2)
                                     @x8))
                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                   (forall ((@x9 Term))
                                    (! (implies
                                      (and
                                       (HasType @x9 Tm_refine_58a8b2d5d7bde63c12b82974347d406b)
                                       ;; def=FStar.Sequence.Permutation.fst(63,8-72,36); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                       (=
                                        (FStar.Sequence.Permutation.find
                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                         x_157b99e815dc43d99415725267e9c452_1
                                         (FStar.Sequence.Util.tail
                                          U_zero
                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                          x_34c432b010d97e5389152e247575bf9d_2))
                                        @x9))
                                      ;; def=Prims.fst(322,2-322,58); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                      (forall ((@x10 Term))
                                       (! (implies
                                         (and
                                          (HasType @x10 Tm_refine_58a8b2d5d7bde63c12b82974347d406b)
                                          ;; def=Prims.fst(322,26-322,41); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                          (=
                                           @x10
                                           (FStar.Sequence.Permutation.find
                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                            x_157b99e815dc43d99415725267e9c452_1
                                            (FStar.Sequence.Util.tail
                                             U_zero
                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                             x_34c432b010d97e5389152e247575bf9d_2)))
                                          ;; def=FStar.Sequence.Permutation.fst(72,10-72,36); use=FStar.Sequence.Permutation.fst(72,10-72,36)
                                          (=
                                           (FStar.Sequence.Permutation.find
                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                            x_157b99e815dc43d99415725267e9c452_1
                                            (FStar.Sequence.Util.tail
                                             U_zero
                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                             x_34c432b010d97e5389152e247575bf9d_2))
                                           @x10))
                                         ;; def=Prims.fst(381,28-381,49); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                         (forall ((@x11 Term))
                                          (! (implies
                                            (HasType
                                             @x11
                                             (FStar.Sequence.Base.seq
                                              U_zero
                                              x_9cd1733a5204f989dbb2f01d5984df93_0))
                                            ;; def=Prims.fst(381,28-381,49); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                            (forall ((@x12 Term))
                                             (! (implies
                                               (and
                                                (HasType
                                                 @x12
                                                 (FStar.Sequence.Base.seq
                                                  U_zero
                                                  x_9cd1733a5204f989dbb2f01d5984df93_0))
                                                ;; def=FStar.Sequence.Permutation.fst(72,10-72,18); use=FStar.Sequence.Permutation.fst(72,10-72,18)
                                                (=
                                                 @x10
                                                 (FStar.Pervasives.Native.Mktuple2
                                                  U_zero
                                                  U_zero
                                                  (FStar.Sequence.Base.seq
                                                   U_zero
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                  (FStar.Sequence.Base.seq
                                                   U_zero
                                                   x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                  @x11
                                                  @x12)))
                                               ;; def=Prims.fst(427,77-427,89); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                               (and
                                                (implies
                                                 ;; def=FStar.Sequence.Permutation.fst(62,41-62,54); use=FStar.Sequence.Permutation.fst(73,28-73,29)
                                                 (>
                                                  (BoxInt_proj_0
                                                   (FStar.Sequence.Util.count
                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                    x_157b99e815dc43d99415725267e9c452_1
                                                    x_34c432b010d97e5389152e247575bf9d_2))
                                                  (BoxInt_proj_0 (BoxInt 0)))
                                                 ;; def=FStar.Sequence.Util.fst(34,21-34,33); use=FStar.Sequence.Permutation.fst(73,28-73,29)
                                                 (or
                                                  label_8
                                                  ;; def=FStar.Sequence.Util.fst(34,21-34,33); use=FStar.Sequence.Permutation.fst(73,28-73,29)
                                                  (>
                                                   (BoxInt_proj_0
                                                    (FStar.Sequence.Base.length
                                                     U_zero
                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                     x_34c432b010d97e5389152e247575bf9d_2))
                                                   (BoxInt_proj_0 (BoxInt 0)))))
                                                ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                (forall ((@x13 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType
                                                     @x13
                                                     Tm_refine_216ab7ea67c2528ed549ada878899da7)
                                                    ;; def=FStar.Sequence.Util.fst(34,13-34,14); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                    (= x_34c432b010d97e5389152e247575bf9d_2 @x13))
                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                   (forall ((@x14 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x14
                                                        (FStar.Sequence.Base.seq
                                                         U_zero
                                                         x_9cd1733a5204f989dbb2f01d5984df93_0))
                                                       ;; def=FStar.Sequence.Permutation.fst(68,4-78,5); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                       (=
                                                        (FStar.Sequence.Util.tail
                                                         U_zero
                                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                                         x_34c432b010d97e5389152e247575bf9d_2)
                                                        @x14))
                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                      (forall ((@x15 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType @x15 Prims.prop)
                                                          ;; def=Prims.fst(620,13-620,14); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                          (=
                                                           (FStar.Sequence.Base.equal
                                                            U_zero
                                                            x_9cd1733a5204f989dbb2f01d5984df93_0
                                                            (FStar.Sequence.Util.tail
                                                             U_zero
                                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                                             x_34c432b010d97e5389152e247575bf9d_2)
                                                            (FStar.Sequence.Base.append
                                                             U_zero
                                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                                             @x11
                                                             (FStar.Sequence.Util.cons
                                                              U_zero
                                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                                              x_157b99e815dc43d99415725267e9c452_1
                                                              @x12)))
                                                           @x15))
                                                         ;; def=Prims.fst(409,29-409,97); use=FStar.Sequence.Permutation.fst(73,6-73,12)
                                                         (and
                                                          ;; def=FStar.Sequence.Permutation.fst(73,13-74,52); use=FStar.Sequence.Permutation.fst(73,6-73,12)
                                                          (or
                                                           label_9
                                                           ;; def=FStar.Sequence.Permutation.fst(73,13-74,52); use=FStar.Sequence.Permutation.fst(73,6-73,12)
                                                           (Valid
                                                            ;; def=FStar.Sequence.Permutation.fst(73,13-74,52); use=FStar.Sequence.Permutation.fst(73,6-73,12)
                                                            (FStar.Sequence.Base.equal
                                                             U_zero
                                                             x_9cd1733a5204f989dbb2f01d5984df93_0
                                                             (FStar.Sequence.Util.tail
                                                              U_zero
                                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                                              x_34c432b010d97e5389152e247575bf9d_2)
                                                             (FStar.Sequence.Base.append
                                                              U_zero
                                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                                              @x11
                                                              (FStar.Sequence.Util.cons
                                                               U_zero
                                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                                               x_157b99e815dc43d99415725267e9c452_1
                                                               @x12)))))
                                                          ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(73,6-73,12)
                                                          (forall ((@x16 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x16 Prims.unit)
                                                              ;; def=FStar.Sequence.Permutation.fst(73,13-74,52); use=FStar.Sequence.Permutation.fst(73,6-73,12)
                                                              (Valid
                                                               ;; def=FStar.Sequence.Permutation.fst(73,13-74,52); use=FStar.Sequence.Permutation.fst(73,6-73,12)
                                                               (FStar.Sequence.Base.equal
                                                                U_zero
                                                                x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                (FStar.Sequence.Util.tail
                                                                 U_zero
                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                 x_34c432b010d97e5389152e247575bf9d_2)
                                                                (FStar.Sequence.Base.append
                                                                 U_zero
                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                 @x11
                                                                 (FStar.Sequence.Util.cons
                                                                  U_zero
                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                  x_157b99e815dc43d99415725267e9c452_1
                                                                  @x12)))))
                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                             (and
                                                              (implies
                                                               ;; def=FStar.Sequence.Permutation.fst(62,41-62,54); use=FStar.Sequence.Permutation.fst(76,36-76,37)
                                                               (>
                                                                (BoxInt_proj_0
                                                                 (FStar.Sequence.Util.count
                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                  x_157b99e815dc43d99415725267e9c452_1
                                                                  x_34c432b010d97e5389152e247575bf9d_2))
                                                                (BoxInt_proj_0 (BoxInt 0)))
                                                               ;; def=FStar.Sequence.Util.fst(32,21-32,33); use=FStar.Sequence.Permutation.fst(76,36-76,37)
                                                               (or
                                                                label_10
                                                                ;; def=FStar.Sequence.Util.fst(32,21-32,33); use=FStar.Sequence.Permutation.fst(76,36-76,37)
                                                                (>
                                                                 (BoxInt_proj_0
                                                                  (FStar.Sequence.Base.length
                                                                   U_zero
                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                   x_34c432b010d97e5389152e247575bf9d_2))
                                                                 (BoxInt_proj_0 (BoxInt 0)))))
                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                              (forall ((@x17 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType
                                                                   @x17
                                                                   Tm_refine_216ab7ea67c2528ed549ada878899da7)
                                                                  ;; def=FStar.Sequence.Util.fst(32,13-32,14); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                  (=
                                                                   x_34c432b010d97e5389152e247575bf9d_2
                                                                   @x17))
                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                 (forall ((@x18 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType
                                                                      @x18
                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                     ;; def=FStar.Sequence.Util.fst(30,13-30,14); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                     (=
                                                                      (FStar.Sequence.Util.head
                                                                       U_zero
                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                       x_34c432b010d97e5389152e247575bf9d_2)
                                                                      @x18))
                                                                    ;; def=Prims.fst(427,77-427,89); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                    (and
                                                                     (implies
                                                                      ;; def=FStar.Sequence.Permutation.fst(62,41-62,54); use=FStar.Sequence.Permutation.fst(76,45-76,46)
                                                                      (>
                                                                       (BoxInt_proj_0
                                                                        (FStar.Sequence.Util.count
                                                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                         x_157b99e815dc43d99415725267e9c452_1
                                                                         x_34c432b010d97e5389152e247575bf9d_2))
                                                                       (BoxInt_proj_0 (BoxInt 0)))
                                                                      ;; def=FStar.Sequence.Util.fst(34,21-34,33); use=FStar.Sequence.Permutation.fst(76,45-76,46)
                                                                      (or
                                                                       label_11
                                                                       ;; def=FStar.Sequence.Util.fst(34,21-34,33); use=FStar.Sequence.Permutation.fst(76,45-76,46)
                                                                       (>
                                                                        (BoxInt_proj_0
                                                                         (FStar.Sequence.Base.length
                                                                          U_zero
                                                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                          x_34c432b010d97e5389152e247575bf9d_2))
                                                                        (BoxInt_proj_0 (BoxInt 0)))))
                                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                     (forall ((@x19 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType
                                                                          @x19
                                                                          Tm_refine_216ab7ea67c2528ed549ada878899da7)
                                                                         ;; def=FStar.Sequence.Util.fst(34,13-34,14); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                         (=
                                                                          x_34c432b010d97e5389152e247575bf9d_2
                                                                          @x19))
                                                                        ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                        (forall ((@x20 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType
                                                                             @x20
                                                                             (FStar.Sequence.Base.seq
                                                                              U_zero
                                                                              x_9cd1733a5204f989dbb2f01d5984df93_0))
                                                                            ;; def=FStar.Sequence.Util.fst(30,19-30,20); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                            (=
                                                                             (FStar.Sequence.Util.tail
                                                                              U_zero
                                                                              x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                              x_34c432b010d97e5389152e247575bf9d_2)
                                                                             @x20))
                                                                           ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                           (forall ((@x21 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x21
                                                                                (FStar.Sequence.Base.seq
                                                                                 U_zero
                                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0))
                                                                               ;; def=FStar.Sequence.Permutation.fst(68,4-78,5); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                               (=
                                                                                (FStar.Sequence.Util.cons
                                                                                 U_zero
                                                                                 x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                 (FStar.Sequence.Util.head
                                                                                  U_zero
                                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                  x_34c432b010d97e5389152e247575bf9d_2)
                                                                                 (FStar.Sequence.Util.tail
                                                                                  U_zero
                                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                  x_34c432b010d97e5389152e247575bf9d_2))
                                                                                @x21))
                                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                              (forall ((@x22 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x22
                                                                                   Prims.prop)
                                                                                  ;; def=Prims.fst(620,13-620,14); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                                  (=
                                                                                   (FStar.Sequence.Base.equal
                                                                                    U_zero
                                                                                    x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                    x_34c432b010d97e5389152e247575bf9d_2
                                                                                    (FStar.Sequence.Util.cons
                                                                                     U_zero
                                                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                     (FStar.Sequence.Util.head
                                                                                      U_zero
                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                      x_34c432b010d97e5389152e247575bf9d_2)
                                                                                     (FStar.Sequence.Util.tail
                                                                                      U_zero
                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                      x_34c432b010d97e5389152e247575bf9d_2)))
                                                                                   @x22))
                                                                                 ;; def=Prims.fst(409,29-409,97); use=FStar.Sequence.Permutation.fst(75,6-75,12)
                                                                                 (and
                                                                                  ;; def=FStar.Sequence.Permutation.fst(75,13-76,49); use=FStar.Sequence.Permutation.fst(75,6-75,12)
                                                                                  (or
                                                                                   label_12
                                                                                   ;; def=FStar.Sequence.Permutation.fst(75,13-76,49); use=FStar.Sequence.Permutation.fst(75,6-75,12)
                                                                                   (Valid
                                                                                    ;; def=FStar.Sequence.Permutation.fst(75,13-76,49); use=FStar.Sequence.Permutation.fst(75,6-75,12)
                                                                                    (FStar.Sequence.Base.equal
                                                                                     U_zero
                                                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                     x_34c432b010d97e5389152e247575bf9d_2
                                                                                     (FStar.Sequence.Util.cons
                                                                                      U_zero
                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                      (FStar.Sequence.Util.head
                                                                                       U_zero
                                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                       x_34c432b010d97e5389152e247575bf9d_2)
                                                                                      (FStar.Sequence.Util.tail
                                                                                       U_zero
                                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                       x_34c432b010d97e5389152e247575bf9d_2)))))
                                                                                  ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(75,6-75,12)
                                                                                  (forall
                                                                                    ((@x23 Term))
                                                                                   (! (implies
                                                                                     (and
                                                                                      (HasType
                                                                                       @x23
                                                                                       Prims.unit)
                                                                                      ;; def=FStar.Sequence.Permutation.fst(75,13-76,49); use=FStar.Sequence.Permutation.fst(75,6-75,12)
                                                                                      (Valid
                                                                                       ;; def=FStar.Sequence.Permutation.fst(75,13-76,49); use=FStar.Sequence.Permutation.fst(75,6-75,12)
                                                                                       (FStar.Sequence.Base.equal
                                                                                        U_zero
                                                                                        x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                        x_34c432b010d97e5389152e247575bf9d_2
                                                                                        (FStar.Sequence.Util.cons
                                                                                         U_zero
                                                                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                         (FStar.Sequence.Util.head
                                                                                          U_zero
                                                                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                          x_34c432b010d97e5389152e247575bf9d_2)
                                                                                         (FStar.Sequence.Util.tail
                                                                                          U_zero
                                                                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                          x_34c432b010d97e5389152e247575bf9d_2)))))
                                                                                     ;; def=Prims.fst(427,77-427,89); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                                     (and
                                                                                      (implies
                                                                                       ;; def=FStar.Sequence.Permutation.fst(62,41-62,54); use=FStar.Sequence.Permutation.fst(77,17-77,18)
                                                                                       (>
                                                                                        (BoxInt_proj_0
                                                                                         (FStar.Sequence.Util.count
                                                                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                          x_157b99e815dc43d99415725267e9c452_1
                                                                                          x_34c432b010d97e5389152e247575bf9d_2))
                                                                                        (BoxInt_proj_0
                                                                                         (BoxInt 0)))
                                                                                       ;; def=FStar.Sequence.Util.fst(32,21-32,33); use=FStar.Sequence.Permutation.fst(77,17-77,18)
                                                                                       (or
                                                                                        label_13
                                                                                        ;; def=FStar.Sequence.Util.fst(32,21-32,33); use=FStar.Sequence.Permutation.fst(77,17-77,18)
                                                                                        (>
                                                                                         (BoxInt_proj_0
                                                                                          (FStar.Sequence.Base.length
                                                                                           U_zero
                                                                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                           x_34c432b010d97e5389152e247575bf9d_2))
                                                                                         (BoxInt_proj_0
                                                                                          (BoxInt 0)))))
                                                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                                      (forall
                                                                                        ((@x24 Term))
                                                                                       (! (implies
                                                                                         (and
                                                                                          (HasType
                                                                                           @x24
                                                                                           Tm_refine_216ab7ea67c2528ed549ada878899da7)
                                                                                          ;; def=FStar.Sequence.Util.fst(32,13-32,14); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                                          (=
                                                                                           x_34c432b010d97e5389152e247575bf9d_2
                                                                                           @x24))
                                                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                                         (forall
                                                                                           ((@x25
                                                                                             Term))
                                                                                          (! (implies
                                                                                            (and
                                                                                             (HasType
                                                                                              @x25
                                                                                              x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                             ;; def=FStar.Sequence.Util.fst(30,13-30,14); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                                             (=
                                                                                              (FStar.Sequence.Util.head
                                                                                               U_zero
                                                                                               x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                               x_34c432b010d97e5389152e247575bf9d_2)
                                                                                              @x25))
                                                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                                            (forall
                                                                                              ((@x26
                                                                                                Term))
                                                                                             (! (implies
                                                                                               (and
                                                                                                (HasType
                                                                                                 @x26
                                                                                                 (FStar.Sequence.Base.seq
                                                                                                  U_zero
                                                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0))
                                                                                                ;; def=FStar.Pervasives.Native.fst(54,33-54,35); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                                                (=
                                                                                                 (FStar.Sequence.Util.cons
                                                                                                  U_zero
                                                                                                  x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                  (FStar.Sequence.Util.head
                                                                                                   U_zero
                                                                                                   x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                   x_34c432b010d97e5389152e247575bf9d_2)
                                                                                                  @x11)
                                                                                                 @x26))
                                                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                                               (forall
                                                                                                 ((@x27
                                                                                                   Term))
                                                                                                (! (implies
                                                                                                  (and
                                                                                                   (HasType
                                                                                                    @x27
                                                                                                    (FStar.Pervasives.Native.tuple2
                                                                                                     U_zero
                                                                                                     U_zero
                                                                                                     (FStar.Sequence.Base.seq
                                                                                                      U_zero
                                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                     (FStar.Sequence.Base.seq
                                                                                                      U_zero
                                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0)))
                                                                                                   ;; def=FStar.Sequence.Permutation.fst(63,8-77,23); use=FStar.Sequence.Permutation.fst(68,4-78,5)
                                                                                                   (=
                                                                                                    (FStar.Pervasives.Native.Mktuple2
                                                                                                     U_zero
                                                                                                     U_zero
                                                                                                     (FStar.Sequence.Base.seq
                                                                                                      U_zero
                                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                     (FStar.Sequence.Base.seq
                                                                                                      U_zero
                                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                     (FStar.Sequence.Util.cons
                                                                                                      U_zero
                                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                      (FStar.Sequence.Util.head
                                                                                                       U_zero
                                                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                       x_34c432b010d97e5389152e247575bf9d_2)
                                                                                                      @x11)
                                                                                                     @x12)
                                                                                                    @x27))
                                                                                                  ;; def=FStar.Sequence.Permutation.fst(66,6-66,59); use=FStar.Sequence.Permutation.fst(77,6-77,23)
                                                                                                  (or
                                                                                                   label_14
                                                                                                   ;; def=FStar.Sequence.Permutation.fst(66,6-66,59); use=FStar.Sequence.Permutation.fst(77,6-77,23)
                                                                                                   (Valid
                                                                                                    ;; def=FStar.Sequence.Permutation.fst(66,6-66,59); use=FStar.Sequence.Permutation.fst(77,6-77,23)
                                                                                                    (FStar.Sequence.Base.equal
                                                                                                     U_zero
                                                                                                     x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                     x_34c432b010d97e5389152e247575bf9d_2
                                                                                                     (FStar.Sequence.Base.append
                                                                                                      U_zero
                                                                                                      x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                      (FStar.Pervasives.Native.fst
                                                                                                       U_zero
                                                                                                       U_zero
                                                                                                       (FStar.Sequence.Base.seq
                                                                                                        U_zero
                                                                                                        x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                       (FStar.Sequence.Base.seq
                                                                                                        U_zero
                                                                                                        x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                       (FStar.Pervasives.Native.Mktuple2
                                                                                                        U_zero
                                                                                                        U_zero
                                                                                                        (FStar.Sequence.Base.seq
                                                                                                         U_zero
                                                                                                         x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                        (FStar.Sequence.Base.seq
                                                                                                         U_zero
                                                                                                         x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                        (FStar.Sequence.Util.cons
                                                                                                         U_zero
                                                                                                         x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                         (FStar.Sequence.Util.head
                                                                                                          U_zero
                                                                                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                          x_34c432b010d97e5389152e247575bf9d_2)
                                                                                                         @x11)
                                                                                                        @x12))
                                                                                                      (FStar.Sequence.Util.cons
                                                                                                       U_zero
                                                                                                       x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                       x_157b99e815dc43d99415725267e9c452_1
                                                                                                       (FStar.Pervasives.Native.snd
                                                                                                        U_zero
                                                                                                        U_zero
                                                                                                        (FStar.Sequence.Base.seq
                                                                                                         U_zero
                                                                                                         x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                        (FStar.Sequence.Base.seq
                                                                                                         U_zero
                                                                                                         x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                        (FStar.Pervasives.Native.Mktuple2
                                                                                                         U_zero
                                                                                                         U_zero
                                                                                                         (FStar.Sequence.Base.seq
                                                                                                          U_zero
                                                                                                          x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                         (FStar.Sequence.Base.seq
                                                                                                          U_zero
                                                                                                          x_9cd1733a5204f989dbb2f01d5984df93_0)
                                                                                                         (FStar.Sequence.Util.cons
                                                                                                          U_zero
                                                                                                          x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                          (FStar.Sequence.Util.head
                                                                                                           U_zero
                                                                                                           x_9cd1733a5204f989dbb2f01d5984df93_0
                                                                                                           x_34c432b010d97e5389152e247575bf9d_2)
                                                                                                          @x11)
                                                                                                         @x12))))))))
                                                                                                 :qid
                                                                                                  @query.33)))
                                                                                              :qid
                                                                                               @query.32)))
                                                                                           :qid
                                                                                            @query.31)))
                                                                                        :qid
                                                                                         @query.30))))
                                                                                    :qid @query.29))))
                                                                                :qid @query.28)))
                                                                             :qid @query.27)))
                                                                          :qid @query.26)))
                                                                       :qid @query.25))))
                                                                   :qid @query.24)))
                                                                :qid @query.23))))
                                                            :qid @query.22))))
                                                        :qid @query.21)))
                                                     :qid @query.20)))
                                                  :qid @query.19))))
                                              :qid @query.18)))
                                           :qid @query.17)))
                                        :qid @query.16)))
                                     :qid @query.15)))
                                  :qid @query.14))))
                              :qid @query.13)))
                           :qid @query.12))))
                       :qid @query.9)))))
                  :qid @query.4)))
               :qid @query.3)))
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

; QUERY ID: (FStar.Sequence.Permutation.find, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; y: a -> bool
(declare-fun Tm_arrow_84543425b818e2d10a976186b8e8c250 (Term) Term)
; kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(80,26-80,27); use=FStar.Sequence.Permutation.fst(82,36-82,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(80,26-80,27); use=FStar.Sequence.Permutation.fst(82,36-82,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2)))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(80,26-80,27); use=FStar.Sequence.Permutation.fst(82,36-82,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1))
     (and
      ;; def=FStar.Sequence.Permutation.fst(80,26-80,27); use=FStar.Sequence.Permutation.fst(82,36-82,37)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1)))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
(declare-fun Tm_abs_fade811bd50c154a512e0065d3196a46 (Term Term) Term)
; typing_Tm_abs_fade811bd50c154a512e0065d3196a46
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,64-67,69); use=FStar.Sequence.Util.fst(67,64-67,69)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_fade811bd50c154a512e0065d3196a46 @x0 @x1)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_fade811bd50c154a512e0065d3196a46 @x0 @x1))
    :qid typing_Tm_abs_fade811bd50c154a512e0065d3196a46))
  :named typing_Tm_abs_fade811bd50c154a512e0065d3196a46))
; interpretation_Tm_abs_fade811bd50c154a512e0065d3196a46
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,64-67,69); use=FStar.Sequence.Util.fst(67,64-67,69)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_fade811bd50c154a512e0065d3196a46 @x1 @x2) @x0)
     (Prims.op_Equality @x1 @x2 @x0))
    :pattern ((ApplyTT (Tm_abs_fade811bd50c154a512e0065d3196a46 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_fade811bd50c154a512e0065d3196a46))
  :named interpretation_Tm_abs_fade811bd50c154a512e0065d3196a46))
; x: a -> s: S.seq a -> nat
(declare-fun Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf (Term) Term)
; kinding_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
  :named kinding_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x2)))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
; interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x1))
     (and
      ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x1) (HasType @x3 (FStar.Sequence.Base.seq U_zero @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.nat))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf.1))
      (IsTotFun @x0)
      ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x1)))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
(declare-fun Tm_abs_247db68279b5f68fd32a6b093ce046fa (Term) Term)
; typing_Tm_abs_247db68279b5f68fd32a6b093ce046fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,40-67,72); use=FStar.Sequence.Util.fst(67,40-67,72)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x0)
     (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x0))
    :pattern ((Tm_abs_247db68279b5f68fd32a6b093ce046fa @x0))
    :qid typing_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
  :named typing_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
; interpretation_Tm_abs_247db68279b5f68fd32a6b093ce046fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,40-67,72); use=FStar.Sequence.Util.fst(67,40-67,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x2) @x0) @x1)
     (FStar.Sequence.Util.count_matches
      U_zero
      @x2
      (Tm_abs_fade811bd50c154a512e0065d3196a46 @x2 @x0)
      @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x2) @x0) @x1))
    :qid interpretation_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
  :named interpretation_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.Sequence.Util.count@tok))
  :named @kick_partial_app_6d573339d6a9f3bfd488c205717b0f7c))
; Encoding query formula : forall (a: Prims.eqtype) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Sequence.Util.count x (FStar.Sequence.Base.singleton x) == 1 ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (fun x s -> FStar.Sequence.Util.count_matches (fun y -> x = y) s) ==
;         FStar.Sequence.Util.count ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let count_singleton_one’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(82,4-82,38)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Sequence.Permutation.fst(81,10-81,38); use=FStar.Sequence.Permutation.fst(82,4-82,38)
              (or
               label_2
               ;; def=FStar.Sequence.Permutation.fst(81,10-81,38); use=FStar.Sequence.Permutation.fst(82,4-82,38)
               (=
                (FStar.Sequence.Util.count @x0 @x1 (FStar.Sequence.Base.singleton U_zero @x0 @x1))
                (BoxInt 1))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(82,4-82,38)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(82,4-82,38)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(82,4-82,38)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(82,4-82,38)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(82,4-82,38)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Sequence.Permutation.fst(82,4-82,17)
             (=
              (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x0)
              (ApplyTT FStar.Sequence.Util.count@tok @x0)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(82,4-82,38)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(82,4-82,38)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.Sequence.Permutation.count_singleton_one, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; y: a -> bool
(declare-fun Tm_arrow_84543425b818e2d10a976186b8e8c250 (Term) Term)
; kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(83,27-83,28); use=FStar.Sequence.Permutation.fst(85,36-85,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(83,27-83,28); use=FStar.Sequence.Permutation.fst(85,36-85,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2)))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(83,27-83,28); use=FStar.Sequence.Permutation.fst(85,36-85,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1))
     (and
      ;; def=FStar.Sequence.Permutation.fst(83,27-83,28); use=FStar.Sequence.Permutation.fst(85,36-85,37)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1)))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
(declare-fun Tm_abs_fade811bd50c154a512e0065d3196a46 (Term Term) Term)
; typing_Tm_abs_fade811bd50c154a512e0065d3196a46
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,64-67,69); use=FStar.Sequence.Util.fst(67,64-67,69)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_fade811bd50c154a512e0065d3196a46 @x0 @x1)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_fade811bd50c154a512e0065d3196a46 @x0 @x1))
    :qid typing_Tm_abs_fade811bd50c154a512e0065d3196a46))
  :named typing_Tm_abs_fade811bd50c154a512e0065d3196a46))
; interpretation_Tm_abs_fade811bd50c154a512e0065d3196a46
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,64-67,69); use=FStar.Sequence.Util.fst(67,64-67,69)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_fade811bd50c154a512e0065d3196a46 @x1 @x2) @x0)
     (Prims.op_Equality @x1 @x2 @x0))
    :pattern ((ApplyTT (Tm_abs_fade811bd50c154a512e0065d3196a46 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_fade811bd50c154a512e0065d3196a46))
  :named interpretation_Tm_abs_fade811bd50c154a512e0065d3196a46))
; x: a -> s: S.seq a -> nat
(declare-fun Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf (Term) Term)
; kinding_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
  :named kinding_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x2)))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
; interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x1))
     (and
      ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x1) (HasType @x3 (FStar.Sequence.Base.seq U_zero @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.nat))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf.1))
      (IsTotFun @x0)
      ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x1)))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
(declare-fun Tm_abs_247db68279b5f68fd32a6b093ce046fa (Term) Term)
; typing_Tm_abs_247db68279b5f68fd32a6b093ce046fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,40-67,72); use=FStar.Sequence.Util.fst(67,40-67,72)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x0)
     (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x0))
    :pattern ((Tm_abs_247db68279b5f68fd32a6b093ce046fa @x0))
    :qid typing_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
  :named typing_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
; interpretation_Tm_abs_247db68279b5f68fd32a6b093ce046fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,40-67,72); use=FStar.Sequence.Util.fst(67,40-67,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x2) @x0) @x1)
     (FStar.Sequence.Util.count_matches
      U_zero
      @x2
      (Tm_abs_fade811bd50c154a512e0065d3196a46 @x2 @x0)
      @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x2) @x0) @x1))
    :qid interpretation_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
  :named interpretation_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.Sequence.Util.count@tok))
  :named @kick_partial_app_6d573339d6a9f3bfd488c205717b0f7c))
; Encoding query formula : forall (a: Prims.eqtype) (x: a) (y: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         (~(x == y) ==> FStar.Sequence.Util.count x (FStar.Sequence.Base.singleton y) == 0) ==>
;         p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (fun x s -> FStar.Sequence.Util.count_matches (fun y -> x = y) s) ==
;         FStar.Sequence.Util.count ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let count_singleton_zero’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(85,4-85,38)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              (implies
               ;; def=FStar.Sequence.Permutation.fst(84,11-84,18); use=FStar.Sequence.Permutation.fst(85,4-85,38)
               (not
                ;; def=FStar.Sequence.Permutation.fst(84,11-84,18); use=FStar.Sequence.Permutation.fst(85,4-85,38)
                (= @x1 @x2))
               ;; def=FStar.Sequence.Permutation.fst(84,23-84,49); use=FStar.Sequence.Permutation.fst(85,4-85,38)
               (or
                label_2
                ;; def=FStar.Sequence.Permutation.fst(84,23-84,49); use=FStar.Sequence.Permutation.fst(85,4-85,38)
                (=
                 (FStar.Sequence.Util.count @x0 @x1 (FStar.Sequence.Base.singleton U_zero @x0 @x2))
                 (BoxInt 0)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(85,4-85,38)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(85,4-85,38)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(85,4-85,38)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(85,4-85,38)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(85,4-85,38)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Sequence.Permutation.fst(85,4-85,17)
             (=
              (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x0)
              (ApplyTT FStar.Sequence.Util.count@tok @x0)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(85,4-85,38)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(85,4-85,38)
             (ApplyTT @x3 @x4)))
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

; QUERY ID: (FStar.Sequence.Permutation.count_singleton_zero, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.op_GreaterThan (Term Term) Term)
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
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
(push) ;; push{1
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; y: a -> bool
(declare-fun Tm_arrow_84543425b818e2d10a976186b8e8c250 (Term) Term)
; kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(86,25-86,26); use=FStar.Sequence.Permutation.fst(90,36-90,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(86,25-86,26); use=FStar.Sequence.Permutation.fst(90,36-90,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2)))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(86,25-86,26); use=FStar.Sequence.Permutation.fst(90,36-90,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1))
     (and
      ;; def=FStar.Sequence.Permutation.fst(86,25-86,26); use=FStar.Sequence.Permutation.fst(90,36-90,37)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1)))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
(declare-fun Tm_abs_fade811bd50c154a512e0065d3196a46 (Term Term) Term)
; typing_Tm_abs_fade811bd50c154a512e0065d3196a46
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,64-67,69); use=FStar.Sequence.Util.fst(67,64-67,69)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_fade811bd50c154a512e0065d3196a46 @x0 @x1)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_fade811bd50c154a512e0065d3196a46 @x0 @x1))
    :qid typing_Tm_abs_fade811bd50c154a512e0065d3196a46))
  :named typing_Tm_abs_fade811bd50c154a512e0065d3196a46))
; interpretation_Tm_abs_fade811bd50c154a512e0065d3196a46
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,64-67,69); use=FStar.Sequence.Util.fst(67,64-67,69)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_fade811bd50c154a512e0065d3196a46 @x1 @x2) @x0)
     (Prims.op_Equality @x1 @x2 @x0))
    :pattern ((ApplyTT (Tm_abs_fade811bd50c154a512e0065d3196a46 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_fade811bd50c154a512e0065d3196a46))
  :named interpretation_Tm_abs_fade811bd50c154a512e0065d3196a46))
; x: a -> s: S.seq a -> nat
(declare-fun Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf (Term) Term)
; kinding_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
  :named kinding_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x2)))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
; interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x1))
     (and
      ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x1) (HasType @x3 (FStar.Sequence.Base.seq U_zero @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.nat))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf.1))
      (IsTotFun @x0)
      ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x1)))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
(declare-fun Tm_abs_247db68279b5f68fd32a6b093ce046fa (Term) Term)
; typing_Tm_abs_247db68279b5f68fd32a6b093ce046fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,40-67,72); use=FStar.Sequence.Util.fst(67,40-67,72)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x0)
     (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x0))
    :pattern ((Tm_abs_247db68279b5f68fd32a6b093ce046fa @x0))
    :qid typing_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
  :named typing_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
; interpretation_Tm_abs_247db68279b5f68fd32a6b093ce046fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,40-67,72); use=FStar.Sequence.Util.fst(67,40-67,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x2) @x0) @x1)
     (FStar.Sequence.Util.count_matches
      U_zero
      @x2
      (Tm_abs_fade811bd50c154a512e0065d3196a46 @x2 @x0)
      @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x2) @x0) @x1))
    :qid interpretation_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
  :named interpretation_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.Sequence.Util.count@tok))
  :named @kick_partial_app_6d573339d6a9f3bfd488c205717b0f7c))
; Encoding query formula : forall (a: Prims.eqtype) (s0: FStar.Sequence.Base.seq a) (s1: FStar.Sequence.Base.seq a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Sequence.Base.length s0 == 0 /\
;     (forall (x: a). FStar.Sequence.Util.count x s0 == FStar.Sequence.Util.count x s1) /\
;     (forall (pure_result: Prims.unit). FStar.Sequence.Base.length s1 == 0 ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (fun x s -> FStar.Sequence.Util.count_matches (fun y -> x = y) s) ==
;         FStar.Sequence.Util.count ==>
;         (forall (k: Prims.pure_post Prims.unit).
;             (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;             (FStar.Sequence.Base.length s1 > 0 == true ==>
;               FStar.Sequence.Base.length s1 > 0 /\
;               (forall (any_result: FStar.Sequence.Base.seq a).
;                   s1 == any_result ==>
;                   (forall (any_result: a).
;                       FStar.Sequence.Util.head s1 == any_result ==>
;                       (forall (any_result: Prims.nat).
;                           FStar.Sequence.Util.count (FStar.Sequence.Util.head s1) s1 == any_result ==>
;                           (forall (return_val: Prims.nat).
;                               return_val ==
;                               FStar.Sequence.Util.count (FStar.Sequence.Util.head s1) s1 ==>
;                               FStar.Sequence.Util.count (FStar.Sequence.Util.head s1) s1 ==
;                               return_val ==>
;                               (forall (any_result: Prims.bool).
;                                   FStar.Sequence.Util.count (FStar.Sequence.Util.head s1) s1 > 0 ==
;                                   any_result ==>
;                                   (forall (any_result: Prims.prop).
;                                       FStar.Sequence.Util.count (FStar.Sequence.Util.head s1) s1 > 0 ==
;                                       any_result ==>
;                                       FStar.Sequence.Util.count (FStar.Sequence.Util.head s1) s1 > 0 /\
;                                       (forall (pure_result: Prims.unit).
;                                           FStar.Sequence.Util.count (FStar.Sequence.Util.head s1) s1 >
;                                           0 ==>
;                                           k pure_result)))))))) /\
;             (~(FStar.Sequence.Base.length s1 > 0 = true) ==>
;               (forall (b: Prims.bool).
;                   FStar.Sequence.Base.length s1 > 0 == b ==>
;                   (forall (any_result: Prims.unit). k any_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let equal_counts_empty’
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
       (HasType @x1 (FStar.Sequence.Base.seq U_zero @x0))
       (HasType @x2 (FStar.Sequence.Base.seq U_zero @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.Sequence.Permutation.fst(88,14-88,30); use=FStar.Sequence.Permutation.fst(90,4-92,35)
          (= (FStar.Sequence.Base.length U_zero @x0 @x1) (BoxInt 0))
          ;; def=FStar.Sequence.Permutation.fst(88,34-88,70); use=FStar.Sequence.Permutation.fst(90,4-92,35)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 @x0)
             ;; def=FStar.Sequence.Permutation.fst(88,45-88,69); use=FStar.Sequence.Permutation.fst(90,4-92,35)
             (= (FStar.Sequence.Util.count @x0 @x4 @x1) (FStar.Sequence.Util.count @x0 @x4 @x2)))
            :qid @query.2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(90,4-92,35)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.Sequence.Permutation.fst(89,14-89,30); use=FStar.Sequence.Permutation.fst(90,4-92,35)
              (or
               label_2
               ;; def=FStar.Sequence.Permutation.fst(89,14-89,30); use=FStar.Sequence.Permutation.fst(90,4-92,35)
               (= (FStar.Sequence.Base.length U_zero @x0 @x2) (BoxInt 0))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(90,4-92,35)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(90,4-92,35)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(90,4-92,35)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(90,4-92,35)
               (ApplyTT @x3 @x4)))
            :qid @query.3)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(90,4-90,17)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Sequence.Permutation.fst(90,4-90,17)
             (=
              (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x0)
              (ApplyTT FStar.Sequence.Util.count@tok @x0)))
            ;; def=Prims.fst(368,4-368,99); use=FStar.Sequence.Permutation.fst(90,4-92,35)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 (Prims.pure_post U_zero Prims.unit))
                ;; def=Prims.fst(368,4-368,99); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                (forall ((@x6 Term))
                 (! (implies
                   ;; def=Prims.fst(368,75-368,81); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                   (Valid
                    ;; def=Prims.fst(368,75-368,81); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                    (ApplyTT @x3 @x6))
                   ;; def=Prims.fst(368,86-368,89); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                   (Valid
                    ;; def=Prims.fst(368,86-368,89); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                    (ApplyTT @x5 @x6)))
                  :weight 0
                  :pattern ((ApplyTT @x5 @x6))
                  :qid @query.6)))
               ;; def=Prims.fst(355,2-355,39); use=FStar.Sequence.Permutation.fst(90,4-92,35)
               (and
                (implies
                 ;; def=FStar.Sequence.Permutation.fst(91,7-91,22); use=FStar.Sequence.Permutation.fst(91,7-91,22)
                 (=
                  (Prims.op_GreaterThan (FStar.Sequence.Base.length U_zero @x0 @x2) (BoxInt 0))
                  (BoxBool true))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                 (and
                  ;; def=FStar.Sequence.Util.fst(32,21-32,33); use=FStar.Sequence.Permutation.fst(92,24-92,26)
                  (or
                   label_3
                   ;; def=FStar.Sequence.Util.fst(32,21-32,33); use=FStar.Sequence.Permutation.fst(92,24-92,26)
                   (>
                    (BoxInt_proj_0 (FStar.Sequence.Base.length U_zero @x0 @x2))
                    (BoxInt_proj_0 (BoxInt 0))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 (FStar.Sequence.Base.seq U_zero @x0))
                      ;; def=FStar.Sequence.Util.fst(32,13-32,14); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                      (= @x2 @x6))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                     (forall ((@x7 Term))
                      (! (implies
                        (and
                         (HasType @x7 @x0)
                         ;; def=FStar.Sequence.Util.fst(67,23-67,24); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                         (= (FStar.Sequence.Util.head U_zero @x0 @x2) @x7))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                        (forall ((@x8 Term))
                         (! (implies
                           (and
                            (HasType @x8 Prims.nat)
                            ;; def=FStar.Sequence.Util.fst(51,8-51,11); use=FStar.Sequence.Permutation.fst(92,12-92,30)
                            (=
                             (FStar.Sequence.Util.count
                              @x0
                              (FStar.Sequence.Util.head U_zero @x0 @x2)
                              @x2)
                             @x8))
                           ;; def=Prims.fst(322,2-322,58); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.nat)
                               ;; def=Prims.fst(322,26-322,41); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                               (=
                                @x9
                                (FStar.Sequence.Util.count
                                 @x0
                                 (FStar.Sequence.Util.head U_zero @x0 @x2)
                                 @x2))
                               ;; def=FStar.Sequence.Permutation.fst(90,4-92,35); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                               (=
                                (FStar.Sequence.Util.count
                                 @x0
                                 (FStar.Sequence.Util.head U_zero @x0 @x2)
                                 @x2)
                                @x9))
                              ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 Prims.bool)
                                  ;; def=Prims.fst(165,9-165,10); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                                  (=
                                   (Prims.op_GreaterThan
                                    (FStar.Sequence.Util.count
                                     @x0
                                     (FStar.Sequence.Util.head U_zero @x0 @x2)
                                     @x2)
                                    (BoxInt 0))
                                   @x10))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                                 (forall ((@x11 Term))
                                  (! (implies
                                    (and
                                     (HasType @x11 Prims.prop)
                                     ;; def=Prims.fst(620,13-620,14); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                                     (=
                                      (Prims.b2t
                                       (Prims.op_GreaterThan
                                        (FStar.Sequence.Util.count
                                         @x0
                                         (FStar.Sequence.Util.head U_zero @x0 @x2)
                                         @x2)
                                        (BoxInt 0)))
                                      @x11))
                                    ;; def=Prims.fst(409,29-409,97); use=FStar.Sequence.Permutation.fst(92,4-92,10)
                                    (and
                                     ;; def=FStar.Sequence.Permutation.fst(92,11-92,35); use=FStar.Sequence.Permutation.fst(92,4-92,10)
                                     (or
                                      label_4
                                      ;; def=FStar.Sequence.Permutation.fst(92,11-92,35); use=FStar.Sequence.Permutation.fst(92,4-92,10)
                                      (>
                                       (BoxInt_proj_0
                                        (FStar.Sequence.Util.count
                                         @x0
                                         (FStar.Sequence.Util.head U_zero @x0 @x2)
                                         @x2))
                                       (BoxInt_proj_0 (BoxInt 0))))
                                     ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(92,4-92,10)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType @x12 Prims.unit)
                                         ;; def=FStar.Sequence.Permutation.fst(92,11-92,35); use=FStar.Sequence.Permutation.fst(92,4-92,10)
                                         (>
                                          (BoxInt_proj_0
                                           (FStar.Sequence.Util.count
                                            @x0
                                            (FStar.Sequence.Util.head U_zero @x0 @x2)
                                            @x2))
                                          (BoxInt_proj_0 (BoxInt 0))))
                                        ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(92,4-92,10)
                                        (Valid
                                         ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(92,4-92,10)
                                         (ApplyTT @x5 @x12)))
                                       :qid @query.13))))
                                   :qid @query.12)))
                                :qid @query.11)))
                             :qid @query.10)))
                          :qid @query.9)))
                       :qid @query.8)))
                    :qid @query.7))))
                (implies
                 ;; def=Prims.fst(355,19-355,21); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                 (not
                  ;; def=FStar.Sequence.Permutation.fst(91,7-91,22); use=FStar.Sequence.Permutation.fst(91,7-91,22)
                  (=
                   (Prims.op_GreaterThan (FStar.Sequence.Base.length U_zero @x0 @x2) (BoxInt 0))
                   (BoxBool true)))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Prims.bool)
                     ;; def=FStar.Sequence.Permutation.fst(91,4-92,35); use=FStar.Sequence.Permutation.fst(91,4-92,35)
                     (=
                      (Prims.op_GreaterThan (FStar.Sequence.Base.length U_zero @x0 @x2) (BoxInt 0))
                      @x6))
                    ;; def=Prims.fst(419,66-419,102); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 Prims.unit)
                       ;; def=Prims.fst(419,90-419,102); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                       (Valid
                        ;; def=Prims.fst(419,90-419,102); use=FStar.Sequence.Permutation.fst(90,4-92,35)
                        (ApplyTT @x5 @x7)))
                      :qid @query.15)))
                   :qid @query.14)))))
              :qid @query.5)))
           :qid @query.4)))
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

; QUERY ID: (FStar.Sequence.Permutation.equal_counts_empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_37a8c43693a470616039366fa4cc9319 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(93,27-93,54); use=FStar.Sequence.Permutation.fst(93,27-93,54)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_37a8c43693a470616039366fa4cc9319 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_37a8c43693a470616039366fa4cc9319 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_37a8c43693a470616039366fa4cc9319))
  :named refinement_kinding_Tm_refine_37a8c43693a470616039366fa4cc9319))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(93,27-93,54); use=FStar.Sequence.Permutation.fst(93,27-93,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_37a8c43693a470616039366fa4cc9319 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Sequence.Base.seq U_zero @x2))
      ;; def=FStar.Sequence.Permutation.fst(93,37-93,51); use=FStar.Sequence.Permutation.fst(93,37-93,51)
      (> (BoxInt_proj_0 (FStar.Sequence.Base.length U_zero @x2 @x1)) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_37a8c43693a470616039366fa4cc9319 @x2)))
    :qid refinement_interpretation_Tm_refine_37a8c43693a470616039366fa4cc9319))
  :named refinement_interpretation_Tm_refine_37a8c43693a470616039366fa4cc9319))
; haseq for Tm_refine_37a8c43693a470616039366fa4cc9319
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(93,27-93,54); use=FStar.Sequence.Permutation.fst(93,27-93,54)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_37a8c43693a470616039366fa4cc9319 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Sequence.Base.seq U_zero @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_37a8c43693a470616039366fa4cc9319 @x0))))
    :qid haseqTm_refine_37a8c43693a470616039366fa4cc9319))
  :named haseqTm_refine_37a8c43693a470616039366fa4cc9319))
; y: a -> bool
(declare-fun Tm_arrow_84543425b818e2d10a976186b8e8c250 (Term) Term)
; kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(93,17-93,18); use=FStar.Sequence.Permutation.fst(95,36-95,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named kinding_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(93,17-93,18); use=FStar.Sequence.Permutation.fst(95,36-95,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x2)))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_84543425b818e2d10a976186b8e8c250))
; interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Permutation.fst(93,17-93,18); use=FStar.Sequence.Permutation.fst(95,36-95,37)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1))
     (and
      ;; def=FStar.Sequence.Permutation.fst(93,17-93,18); use=FStar.Sequence.Permutation.fst(95,36-95,37)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x1)))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_84543425b818e2d10a976186b8e8c250))
(declare-fun Tm_abs_fade811bd50c154a512e0065d3196a46 (Term Term) Term)
; typing_Tm_abs_fade811bd50c154a512e0065d3196a46
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,64-67,69); use=FStar.Sequence.Util.fst(67,64-67,69)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType
     (Tm_abs_fade811bd50c154a512e0065d3196a46 @x0 @x1)
     (Tm_arrow_84543425b818e2d10a976186b8e8c250 @x0))
    :pattern ((Tm_abs_fade811bd50c154a512e0065d3196a46 @x0 @x1))
    :qid typing_Tm_abs_fade811bd50c154a512e0065d3196a46))
  :named typing_Tm_abs_fade811bd50c154a512e0065d3196a46))
; interpretation_Tm_abs_fade811bd50c154a512e0065d3196a46
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,64-67,69); use=FStar.Sequence.Util.fst(67,64-67,69)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (Tm_abs_fade811bd50c154a512e0065d3196a46 @x1 @x2) @x0)
     (Prims.op_Equality @x1 @x2 @x0))
    :pattern ((ApplyTT (Tm_abs_fade811bd50c154a512e0065d3196a46 @x1 @x2) @x0))
    :qid interpretation_Tm_abs_fade811bd50c154a512e0065d3196a46))
  :named interpretation_Tm_abs_fade811bd50c154a512e0065d3196a46))
; x: a -> s: S.seq a -> nat
(declare-fun Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf (Term) Term)
; kinding_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
  :named kinding_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x2)))
    :qid FStar.Sequence.Permutation_pre_typing_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
  :named FStar.Sequence.Permutation_pre_typing_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
; interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x1))
     (and
      ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x1) (HasType @x3 (FStar.Sequence.Base.seq U_zero @x1)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.nat))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf.1))
      (IsTotFun @x0)
      ;; def=FStar.Sequence.Util.fst(67,31-67,36); use=FStar.Sequence.Util.fst(67,31-67,36)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x1)))
    :qid FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
  :named FStar.Sequence.Permutation_interpretation_Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf))
(declare-fun Tm_abs_247db68279b5f68fd32a6b093ce046fa (Term) Term)
; typing_Tm_abs_247db68279b5f68fd32a6b093ce046fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,40-67,72); use=FStar.Sequence.Util.fst(67,40-67,72)
  (forall ((@x0 Term))
   (! (HasType
     (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x0)
     (Tm_arrow_fb43e732abdc0bdb09a57d88c4003fcf @x0))
    :pattern ((Tm_abs_247db68279b5f68fd32a6b093ce046fa @x0))
    :qid typing_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
  :named typing_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
; interpretation_Tm_abs_247db68279b5f68fd32a6b093ce046fa
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Sequence.Util.fst(67,40-67,72); use=FStar.Sequence.Util.fst(67,40-67,72)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x2) @x0) @x1)
     (FStar.Sequence.Util.count_matches
      U_zero
      @x2
      (Tm_abs_fade811bd50c154a512e0065d3196a46 @x2 @x0)
      @x1))
    :pattern ((ApplyTT (ApplyTT (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x2) @x0) @x1))
    :qid interpretation_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
  :named interpretation_Tm_abs_247db68279b5f68fd32a6b093ce046fa))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (Valid (ApplyTT __uu__PartialApp FStar.Sequence.Util.count@tok))
  :named @kick_partial_app_6d573339d6a9f3bfd488c205717b0f7c))
; Encoding query formula : forall (a: Prims.eqtype) (x: FStar.Sequence.Base.seq a {FStar.Sequence.Base.length x > 0}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.Sequence.Util.count (FStar.Sequence.Util.head x) x > 0 ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         (fun x s -> FStar.Sequence.Util.count_matches (fun y -> x = y) s) ==
;         FStar.Sequence.Util.count ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let count_head’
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
      (and (HasType @x0 Prims.eqtype) (HasType @x1 (Tm_refine_37a8c43693a470616039366fa4cc9319 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(95,4-95,38)
          (forall ((@x3 Term))
           (! (implies
             (and
              (or label_1 (HasType @x3 Prims.unit))
              ;; def=FStar.Sequence.Permutation.fst(94,10-94,32); use=FStar.Sequence.Permutation.fst(95,4-95,38)
              (or
               label_2
               ;; def=FStar.Sequence.Permutation.fst(94,10-94,32); use=FStar.Sequence.Permutation.fst(95,4-95,38)
               (>
                (BoxInt_proj_0
                 (FStar.Sequence.Util.count @x0 (FStar.Sequence.Util.head U_zero @x0 @x1) @x1))
                (BoxInt_proj_0 (BoxInt 0)))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(95,4-95,38)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(95,4-95,38)
              (ApplyTT @x2 @x3)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(95,4-95,38)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(95,4-95,38)
               (ApplyTT @x2 @x3)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.Sequence.Permutation.fst(95,4-95,38)
         (forall ((@x3 Term))
          (! (implies
            (and
             (HasType @x3 Prims.unit)
             ;; def=FStar.Pervasives.fsti(180,60-180,78); use=FStar.Sequence.Permutation.fst(95,4-95,17)
             (=
              (Tm_abs_247db68279b5f68fd32a6b093ce046fa @x0)
              (ApplyTT FStar.Sequence.Util.count@tok @x0)))
            ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(95,4-95,38)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=FStar.Sequence.Permutation.fst(95,4-95,38)
             (ApplyTT @x2 @x3)))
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

; QUERY ID: (FStar.Sequence.Permutation.count_head, 1)
; STATUS: unsat
