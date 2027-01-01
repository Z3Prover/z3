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
(declare-sort Term)
(declare-sort Universe)
(declare-fun U_max (Universe Universe) Universe)
(declare-fun Term_constr_id (Term) Int)
(declare-datatypes () ((Fuel 
(ZFuel) 
(SFuel (prec Fuel)))))
(declare-fun MaxIFuel () Fuel)
(declare-fun Valid (Term) Bool)
(declare-fun HasTypeFuel (Fuel Term Term) Bool)
(define-fun HasTypeZ ((x Term) (t Term)) Bool
(HasTypeFuel ZFuel x t))
(define-fun HasType ((x Term) (t Term)) Bool
(HasTypeFuel MaxIFuel x t))
(assert (forall ((f Fuel) (x Term) (t Term))
(! (= (HasTypeFuel (SFuel f) x t)
(HasTypeZ x t))
:pattern ((HasTypeFuel (SFuel f) x t)))))
(declare-fun ApplyTT (Term Term) Term)
(declare-fun Tm_type (Universe) Term)
(declare-fun Tm_unit () Term)
(declare-fun BoxBool (Bool) Term)
(declare-fun BoxBool_proj_0 (Term) Bool)
(assert
 (! (forall ((@u0 Bool))
   (! (= (BoxBool_proj_0 (BoxBool @u0)) @u0)
    :pattern ((BoxBool @u0))
    :qid projection_inverse_BoxBool_proj_0))
  :named projection_inverse_BoxBool_proj_0))
(declare-fun FStar.Bijection.__proj__Mkbijection__item__left@tok (Universe Universe) Term)
(declare-fun FStar.Bijection.__proj__Mkbijection__item__right@tok (Universe Universe) Term)
(declare-fun FStar.Bijection.op_Equals_Tilde (Universe Universe Term Term) Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(push)
(push)
(set-option :rlimit 2500000)
(set-option :rlimit 0)
(pop)
(pop)
(push)
(push)
(set-option :rlimit 2500000)
(set-option :rlimit 0)
(pop)
(pop)
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3))
      (HasType @x5 @x2))
     ;; def=FStar.Bijection.fsti(33,10-33,35); use=FStar.Bijection.fst(10,4-10,15)
     (=
      @x5
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
        @x4)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
         @x4)
        @x5))))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
        @x4)
       @x5))
    :qid lemma_FStar.Bijection.bij_inv_fwd))
  :named lemma_FStar.Bijection.bij_inv_fwd))
(push)
(push)
(set-option :rlimit 2500000)
(set-option :rlimit 0)
(pop)
(pop)
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Tm_type @u1))
      (HasType @x4 (FStar.Bijection.op_Equals_Tilde @u0 @u1 @x2 @x3))
      (HasType @x5 @x3))
     ;; def=FStar.Bijection.fsti(37,10-37,35); use=FStar.Bijection.fst(15,4-15,14)
     (=
      @x5
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__right@tok @u0 @u1) @x2) @x3)
        @x4)
       (ApplyTT
        (ApplyTT
         (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
         @x4)
        @x5))))
    :pattern
     ((ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.Bijection.__proj__Mkbijection__item__left@tok @u0 @u1) @x2) @x3)
        @x4)
       @x5))
    :qid lemma_FStar.Bijection.bij_inv_bk))
  :named lemma_FStar.Bijection.bij_inv_bk))
(push)
(push)
(set-option :rlimit 2500000)
(set-option :rlimit 0)
(pop)
(pop)
(push)
(push)
(set-option :rlimit 2500000)
(set-option :rlimit 0)
(pop)
(pop)
(push)
(push)
(set-option :rlimit 2500000)
(set-option :rlimit 0)
(pop)
(pop)
(push)
(push)
(set-option :rlimit 2500000)
(set-option :rlimit 0)
(pop)
(pop)
(push)
(push)
(set-option :rlimit 2500000)
(set-option :rlimit 0)
(pop)
(pop)
(declare-fun FStar.Pervasives.Inl (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Inl_@0 (Term) Universe)
(declare-fun FStar.Pervasives.Inl_@1 (Term) Universe)
(declare-fun FStar.Pervasives.Inl_@a (Term) Term)
(declare-fun FStar.Pervasives.Inl_@b (Term) Term)
(declare-fun FStar.Pervasives.Inl_@v (Term) Term)
(declare-fun FStar.Pervasives.Inr (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Inr_@0 (Term) Universe)
(declare-fun FStar.Pervasives.Inr_@1 (Term) Universe)
(declare-fun FStar.Pervasives.Inr_@a (Term) Term)
(declare-fun FStar.Pervasives.Inr_@b (Term) Term)
(declare-fun FStar.Pervasives.Inr_@v (Term) Term)
(declare-fun FStar.Pervasives.either (Universe Universe Term Term) Term)
(declare-fun FStar.Pervasives.uu___is_Inl (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.uu___is_Inr (Universe Universe Term Term Term) Term)
(declare-fun
 Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
 (Universe Universe Term Term Universe Universe Term Term)
 Term)
(define-fun is-FStar.Pervasives.Inl ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 448)
  (=
   __@x0
   (FStar.Pervasives.Inl
    (FStar.Pervasives.Inl_@0 __@x0)
    (FStar.Pervasives.Inl_@1 __@x0)
    (FStar.Pervasives.Inl_@a __@x0)
    (FStar.Pervasives.Inl_@b __@x0)
    (FStar.Pervasives.Inl_@v __@x0)))))
(define-fun is-FStar.Pervasives.Inr ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 453)
  (=
   __@x0
   (FStar.Pervasives.Inr
    (FStar.Pervasives.Inr_@0 __@x0)
    (FStar.Pervasives.Inr_@1 __@x0)
    (FStar.Pervasives.Inr_@a __@x0)
    (FStar.Pervasives.Inr_@b __@x0)
    (FStar.Pervasives.Inr_@v __@x0)))))
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 448 (Term_constr_id (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inl))
  :named constructor_distinct_FStar.Pervasives.Inl))
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 453 (Term_constr_id (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inr))
  :named constructor_distinct_FStar.Pervasives.Inr))
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Pervasives.Inl))
  :named data_elim_FStar.Pervasives.Inl))
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Pervasives.Inr))
  :named data_elim_FStar.Pervasives.Inr))
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4) (BoxBool (is-FStar.Pervasives.Inl @x4)))
    :pattern ((FStar.Pervasives.uu___is_Inl @u0 @u1 @x2 @x3 @x4))
    :qid disc_equation_FStar.Pervasives.Inl))
  :named disc_equation_FStar.Pervasives.Inl))
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4) (BoxBool (is-FStar.Pervasives.Inr @x4)))
    :pattern ((FStar.Pervasives.uu___is_Inr @u0 @u1 @x2 @x3 @x4))
    :qid disc_equation_FStar.Pervasives.Inr))
  :named disc_equation_FStar.Pervasives.Inr))
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5))
     (or
      (and
       (is-FStar.Pervasives.Inl @x1)
       (= @u2 (FStar.Pervasives.Inl_@0 @x1))
       (= @u3 (FStar.Pervasives.Inl_@1 @x1))
       (= @x4 (FStar.Pervasives.Inl_@a @x1))
       (= @x5 (FStar.Pervasives.Inl_@b @x1)))
      (and
       (is-FStar.Pervasives.Inr @x1)
       (= @u2 (FStar.Pervasives.Inr_@0 @x1))
       (= @u3 (FStar.Pervasives.Inr_@1 @x1))
       (= @x4 (FStar.Pervasives.Inr_@a @x1))
       (= @x5 (FStar.Pervasives.Inr_@b @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Pervasives.either))
  :named fuel_guarded_inversion_FStar.Pervasives.either))
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@0 (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@0))
  :named projection_inverse_FStar.Pervasives.Inl_@0))
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@1 (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@1))
  :named projection_inverse_FStar.Pervasives.Inl_@1))
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@a (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@a))
  :named projection_inverse_FStar.Pervasives.Inl_@a))
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@b (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@b))
  :named projection_inverse_FStar.Pervasives.Inl_@b))
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@v (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@v))
  :named projection_inverse_FStar.Pervasives.Inl_@v))
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@0 (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@0))
  :named projection_inverse_FStar.Pervasives.Inr_@0))
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@1 (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@1))
  :named projection_inverse_FStar.Pervasives.Inr_@1))
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@a (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@a))
  :named projection_inverse_FStar.Pervasives.Inr_@a))
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@b (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@b))
  :named projection_inverse_FStar.Pervasives.Inr_@b))
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@v (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@v))
  :named projection_inverse_FStar.Pervasives.Inr_@v))
(push)
(declare-fun uu___481 () Universe)
(declare-fun uu___482 () Universe)
(declare-fun uu___483 () Universe)
(declare-fun uu___484 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun
 Tm_arrow_a5499469f24f47f4c00a4b1250605748
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_4d7696beddb10aa7446897253eb167b1
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
(declare-fun
 Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b
 (Universe Universe Term Term Universe Universe Term Term Term Term)
 Term)
(push)
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___481))
       (HasType @x1 (Tm_type uu___482))
       (HasType @x2 (Tm_type uu___483))
       (HasType @x3 (Tm_type uu___484))
       (HasType @x4 (FStar.Bijection.op_Equals_Tilde uu___481 uu___482 @x0 @x1))
       (HasType @x5 (FStar.Bijection.op_Equals_Tilde uu___483 uu___484 @x2 @x3)))
      ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(114,2-121,29)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Tm_type (U_max uu___481 uu___483)))
          ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(114,2-121,29)
          (= @x6 (FStar.Pervasives.either uu___481 uu___483 @x0 @x2)))
         ;; def=Prims.fst(322,2-322,58); use=FStar.Bijection.fsti(114,2-121,29)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 (Tm_type (U_max uu___482 uu___484)))
             ;; def=Prims.fst(322,26-322,41); use=FStar.Bijection.fsti(114,2-121,29)
             (= @x7 (FStar.Pervasives.either uu___482 uu___484 @x1 @x3)))
            ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(114,2-121,29)
            (and
             ;; def=FStar.Bijection.fsti(114,2-121,29); use=FStar.Bijection.fsti(114,2-121,29)
             (forall ((@x8 Term))
              (! (implies
                (HasType @x8 (FStar.Pervasives.either uu___481 uu___483 @x0 @x2))
                ;; def=FStar.Bijection.fsti(114,2-121,29); use=FStar.Bijection.fsti(114,2-121,29)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType
                     @x9
                     (Prims.pure_post
                      (U_max uu___482 uu___484)
                      (FStar.Pervasives.either uu___482 uu___484 @x1 @x3)))
                    ;; def=Prims.fst(368,29-368,90); use=FStar.Bijection.fsti(114,20-116,31)
                    (forall ((@x10 Term))
                     (! ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(114,20-116,31)
                      (Valid
                       ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(114,20-116,31)
                       (ApplyTT @x9 @x10))
                      :pattern ((ApplyTT @x9 @x10))
                      :qid @query.5))
                    ;; def=FStar.Bijection.fsti(114,15-114,16); use=FStar.Bijection.fsti(114,26-114,27)
                    (not
                     ;; def=FStar.Bijection.fsti(114,15-114,16); use=FStar.Bijection.fsti(114,26-114,27)
                     (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inl uu___481 uu___483 @x0 @x2 @x8)))
                    ;; def=FStar.Bijection.fsti(114,15-114,16); use=FStar.Bijection.fsti(114,26-114,27)
                    (not
                     ;; def=FStar.Bijection.fsti(114,15-114,16); use=FStar.Bijection.fsti(114,26-114,27)
                     (BoxBool_proj_0 (FStar.Pervasives.uu___is_Inr uu___481 uu___483 @x0 @x2 @x8))))
                   label_1)
                  :qid @query.4)))
               :qid @query.3))
             ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(114,2-121,29)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType
                  @x8
                  (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
                   uu___481
                   uu___483
                   @x0
                   @x2
                   uu___482
                   uu___484
                   @x1
                   @x3))
                 ;; def=FStar.Bijection.fsti(19,2-116,31); use=FStar.Bijection.fsti(114,2-121,29)
                 (=
                  (Tm_abs_a0f2f21d3c09b0e240c81dfc7926823b
                   uu___481
                   uu___483
                   @x0
                   @x2
                   uu___482
                   uu___484
                   @x1
                   @x3
                   @x4
                   @x5)
                  @x8))
                ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(114,2-121,29)
                (and
                 ;; def=FStar.Bijection.fsti(114,2-121,29); use=FStar.Bijection.fsti(114,2-121,29)
                 (forall ((@x9 Term))
                  (! (implies
                    (HasType @x9 (FStar.Pervasives.either uu___482 uu___484 @x1 @x3))
                    ;; def=FStar.Bijection.fsti(114,2-121,29); use=FStar.Bijection.fsti(114,2-121,29)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType
                         @x10
                         (Prims.pure_post
                          (U_max uu___481 uu___483)
                          (FStar.Pervasives.either uu___481 uu___483 @x0 @x2)))
                        ;; def=Prims.fst(368,29-368,90); use=FStar.Bijection.fsti(117,19-119,30)
                        (forall ((@x11 Term))
                         (! ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(117,19-119,30)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=FStar.Bijection.fsti(117,19-119,30)
                           (ApplyTT @x10 @x11))
                          :pattern ((ApplyTT @x10 @x11))
                          :qid @query.9))
                        ;; def=FStar.Bijection.fsti(117,14-117,15); use=FStar.Bijection.fsti(117,25-117,26)
                        (not
                         ;; def=FStar.Bijection.fsti(117,14-117,15); use=FStar.Bijection.fsti(117,25-117,26)
                         (BoxBool_proj_0
                          (FStar.Pervasives.uu___is_Inl uu___482 uu___484 @x1 @x3 @x9)))
                        ;; def=FStar.Bijection.fsti(117,14-117,15); use=FStar.Bijection.fsti(117,25-117,26)
                        (not
                         ;; def=FStar.Bijection.fsti(117,14-117,15); use=FStar.Bijection.fsti(117,25-117,26)
                         (BoxBool_proj_0
                          (FStar.Pervasives.uu___is_Inr uu___482 uu___484 @x1 @x3 @x9))))
                       label_2)
                      :qid @query.8)))
                   :qid @query.7))
                 ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(114,2-121,29)
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType
                      @x9
                      (Tm_ghost_arrow_9620fb03fa23618f34b43b7625c2abb3
                       uu___482
                       uu___484
                       @x1
                       @x3
                       uu___481
                       uu___483
                       @x0
                       @x2))
                     ;; def=FStar.Bijection.fsti(20,2-119,30); use=FStar.Bijection.fsti(114,2-121,29)
                     (=
                      (Tm_abs_4d7696beddb10aa7446897253eb167b1
                       uu___482
                       uu___484
                       @x1
                       @x3
                       uu___481
                       uu___483
                       @x0
                       @x2
                       @x4
                       @x5)
                      @x9))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.Bijection.fsti(114,2-121,29)
                    (and
                     ;; def=FStar.Bijection.fsti(114,2-121,29); use=FStar.Bijection.fsti(114,2-121,29)
                     (forall ((@x10 Term))
                      (! (implies
                        (HasType @x10 (FStar.Pervasives.either uu___481 uu___483 @x0 @x2))
                        ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(120,25-120,27)
                        (or
                         label_3
                         ;; def=FStar.Bijection.fsti(25,29-25,50); use=FStar.Bijection.fsti(120,25-120,27)
                         (=
                          (let
                            ((@lb11
                              (let ((@lb11 @x10))
                               (ite
                                (is-FStar.Pervasives.Inl @lb11)
                                (FStar.Pervasives.Inl
                                 uu___482
                                 uu___484
                                 @x1
                                 @x3
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                      uu___481
                                      uu___482)
                                     @x0)
                                    @x1)
                                   @x4)
                                  (FStar.Pervasives.Inl_@v @lb11)))
                                (ite
                                 (is-FStar.Pervasives.Inr @lb11)
                                 (FStar.Pervasives.Inr
                                  uu___482
                                  uu___484
                                  @x1
                                  @x3
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                       uu___483
                                       uu___484)
                                      @x2)
                                     @x3)
                                    @x5)
                                   (FStar.Pervasives.Inr_@v @lb11)))
                                 Tm_unit)))))
                           (ite
                            (is-FStar.Pervasives.Inl @lb11)
                            (FStar.Pervasives.Inl
                             uu___481
                             uu___483
                             @x0
                             @x2
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                  uu___481
                                  uu___482)
                                 @x0)
                                @x1)
                               @x4)
                              (FStar.Pervasives.Inl_@v @lb11)))
                            (ite
                             (is-FStar.Pervasives.Inr @lb11)
                             (FStar.Pervasives.Inr
                              uu___481
                              uu___483
                              @x0
                              @x2
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT
                                  (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                   uu___483
                                   uu___484)
                                  @x2)
                                 @x3)
                                @x5)
                               (FStar.Pervasives.Inr_@v @lb11)))
                             Tm_unit)))
                          @x10)))
                       :qid @query.11))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.Bijection.fsti(114,2-121,29)
                     (forall ((@x10 Term))
                      (! (implies
                        (HasType
                         @x10
                         (Tm_arrow_a5499469f24f47f4c00a4b1250605748
                          uu___481
                          uu___483
                          @x0
                          @x2
                          uu___482
                          uu___484
                          @x1
                          @x4
                          @x3
                          @x5))
                        ;; def=FStar.Bijection.fsti(114,2-121,29); use=FStar.Bijection.fsti(114,2-121,29)
                        (forall ((@x11 Term))
                         (! (implies
                           (HasType @x11 (FStar.Pervasives.either uu___482 uu___484 @x1 @x3))
                           ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(121,25-121,27)
                           (or
                            label_4
                            ;; def=FStar.Bijection.fsti(26,29-26,50); use=FStar.Bijection.fsti(121,25-121,27)
                            (=
                             (let
                               ((@lb12
                                 (let ((@lb12 @x11))
                                  (ite
                                   (is-FStar.Pervasives.Inl @lb12)
                                   (FStar.Pervasives.Inl
                                    uu___481
                                    uu___483
                                    @x0
                                    @x2
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                         uu___481
                                         uu___482)
                                        @x0)
                                       @x1)
                                      @x4)
                                     (FStar.Pervasives.Inl_@v @lb12)))
                                   (ite
                                    (is-FStar.Pervasives.Inr @lb12)
                                    (FStar.Pervasives.Inr
                                     uu___481
                                     uu___483
                                     @x0
                                     @x2
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT
                                         (FStar.Bijection.__proj__Mkbijection__item__left@tok
                                          uu___483
                                          uu___484)
                                         @x2)
                                        @x3)
                                       @x5)
                                      (FStar.Pervasives.Inr_@v @lb12)))
                                    Tm_unit)))))
                              (ite
                               (is-FStar.Pervasives.Inl @lb12)
                               (FStar.Pervasives.Inl
                                uu___482
                                uu___484
                                @x1
                                @x3
                                (ApplyTT
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                     uu___481
                                     uu___482)
                                    @x0)
                                   @x1)
                                  @x4)
                                 (FStar.Pervasives.Inl_@v @lb12)))
                               (ite
                                (is-FStar.Pervasives.Inr @lb12)
                                (FStar.Pervasives.Inr
                                 uu___482
                                 uu___484
                                 @x1
                                 @x3
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (FStar.Bijection.__proj__Mkbijection__item__right@tok
                                      uu___483
                                      uu___484)
                                     @x2)
                                    @x3)
                                   @x5)
                                  (FStar.Pervasives.Inr_@v @lb12)))
                                Tm_unit)))
                             @x11)))
                          :qid @query.13)))
                       :qid @query.12))))
                   :qid @query.10))))
               :qid @query.6))))
           :qid @query.2)))
        :qid @query.1)))
     :qid @query)))
  :named @query))
(set-option :rlimit 2500000)
(check-sat)
