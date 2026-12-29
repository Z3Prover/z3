module Z3.Datatype.Soundness

open Z3.Ast.Syntax
open Z3.Ast.Tags
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module I = Z3.Arith.Integer.Semantics
module R = Z3.Proof.Clause
module B = Z3.Bool.TruthTable
module BS = Z3.Bool.Syntax
module Scope = Z3.Ast.Scope
module L = FStar.List.Tot
module N = Z3.Bool.NormalForm
module CS = Z3.Proof.ClausalSemantics

let rec lemma_recognizer_tag (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires Some? (S.find_recognizer f cs))
          (ensures f.interp == Some Z3.Datatype.Syntax.op_recognizer)
          (decreases cs) =
  match cs with
  | [] -> ()
  | c :: rest ->
    (match S.constructor_id c.constructor with
     | Some (owner, tag) ->
       if Z3.Datatype.Syntax.recognizer f (Var 0 c.constructor.range) <> Some (owner, tag)
       then lemma_recognizer_tag f rest
     | None -> lemma_recognizer_tag f rest)

let rec lemma_accessor_tag (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires Some? (S.find_accessor f cs))
          (ensures f.interp == Some Z3.Datatype.Syntax.op_accessor)
          (decreases cs) =
  match cs with
  | [] -> ()
  | c :: rest ->
    (match S.constructor_id c.constructor, Z3.Datatype.Syntax.accessor f (Var 0 c.constructor.range) with
     | Some _, Some _ -> ()
     | _, _ -> lemma_accessor_tag f rest)

let lemma_recognizer_dispatch (s:S.checked_schema) (f:func_decl)
  : Lemma (requires Some? (S.find_recognizer f s.cases))
          (ensures T.classify f == T.Other /\ I.classify f == I.Other /\
                   not (L.mem f (S.signature s))) =
  lemma_recognizer_tag f s.cases;
  if L.mem f (S.signature s) then T.lemma_registered_constructor s f

let lemma_accessor_dispatch (s:S.checked_schema) (f:func_decl)
  : Lemma (requires Some? (S.find_accessor f s.cases))
          (ensures T.classify f == T.Other /\ I.classify f == I.Other /\
                   not (L.mem f (S.signature s)) /\
                   S.find_recognizer f s.cases == None) =
  lemma_accessor_tag f s.cases;
  if L.mem f (S.signature s) then T.lemma_registered_constructor s f;
  match S.find_recognizer f s.cases with
  | Some _ -> lemma_recognizer_tag f s.cases
  | None -> ()

let lemma_recognizer (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (f:func_decl) (arg:expr)
  : Lemma (requires Some? (S.find_recognizer f s.cases) /\ Scope.scoped [] (App f [arg]))
          (ensures T.truth s bc eq other (App f [arg]) ==
                   V.recognize (Some?.v (S.find_recognizer f s.cases)).constructor
                     (T.evaluate s bc eq other arg)) =
  lemma_recognizer_dispatch s f

let rec lemma_arguments_index (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (args:list expr) (ss:list sort) (n:nat)
  : Lemma (requires Scope.scoped_args [] args /\ sorts_match args ss /\ n < L.length ss)
          (ensures n < L.length args /\
                   n < L.length (T.evaluate_arguments s bc eq other args ss) /\
                   Scope.scoped [] (L.index args n) /\
                   get_sort (L.index args n) == L.index ss n /\
                   L.index (T.evaluate_arguments s bc eq other args ss) n ==
                     T.evaluate s bc eq other (L.index args n))
          (decreases args) =
  match args, ss with
  | a :: rest, t :: tail ->
    V.lemma_sort_eq (get_sort a) t;
    if n > 0 then lemma_arguments_index s bc eq other rest tail (n - 1)
  | _, _ -> ()

let lemma_accessor (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (f:func_decl) (g:func_decl) (args:list expr)
  : Lemma (requires Some? (S.find_accessor f s.cases) /\
                    g == (Some?.v (S.find_accessor f s.cases)).matched_case.constructor /\
                    L.mem g (S.signature s) /\ Scope.scoped [] (App f [App g args]))
          (ensures
            (let r = Some?.v (S.find_accessor f s.cases) in
             r.field < L.length args /\
             Scope.scoped [] (L.index args r.field) /\
             T.evaluate s bc eq other (App f [App g args]) ==
             T.evaluate s bc eq other (L.index args r.field))) =
  let r = Some?.v (S.find_accessor f s.cases) in
  lemma_accessor_dispatch s f;
  assert (I.application s bc eq.integers other f
            (T.evaluate_arguments s bc eq other [App g args] f.domain) ==
          S.application s bc other f
            (T.evaluate_arguments s bc eq other [App g args] f.domain));
  V.lemma_fields_index (S.signature s) g.domain
    (T.evaluate_arguments s bc eq other args g.domain) r.field;
  lemma_arguments_index s bc eq other args g.domain r.field

let rec lemma_field_equalities (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (xs ys:list expr) (ss:list sort)
  : Lemma (requires Scope.scoped_args [] xs /\ Scope.scoped_args [] ys /\
                    sorts_match xs ss /\ sorts_match ys ss)
          (ensures Scope.scoped_args [] (field_equalities xs ys) /\
                   (forall (e:expr). L.mem e (field_equalities xs ys) ==> get_sort e == bool_sort) /\
                   (T.evaluate_arguments s bc eq other xs ss ==
                    T.evaluate_arguments s bc eq other ys ss <==>
                    B.geval_args (T.truth s bc eq other) B.And (L.map B.Atom (field_equalities xs ys))))
          (decreases xs) =
  match xs, ys, ss with
  | x :: rest, y :: tail, t :: remaining ->
    V.lemma_sort_eq (get_sort x) t;
    V.lemma_sort_eq (get_sort y) t;
    assert (Scope.scoped [] (R.mk_eq_expr x y));
    assert_norm (get_sort (R.mk_eq_expr x y) == bool_sort);
    T.lemma_equality s bc eq other x y;
    lemma_field_equalities s bc eq other rest tail remaining;
    assert_norm (field_equalities xs ys == R.mk_eq_expr x y :: field_equalities rest tail);
    assert_norm (T.evaluate_arguments s bc eq other xs ss ==
      T.evaluate s bc eq other x :: T.evaluate_arguments s bc eq other rest remaining);
    assert_norm (T.evaluate_arguments s bc eq other ys ss ==
      T.evaluate s bc eq other y :: T.evaluate_arguments s bc eq other tail remaining)
  | _, _, _ -> ()

let rec lemma_boolean_domain (es:list expr)
  : Lemma (requires forall (e:expr). L.mem e es ==> get_sort e == bool_sort)
          (ensures T.boolean_sorts (R.boolean_domain es) /\ sorts_match es (R.boolean_domain es))
          (decreases es) =
  match es with [] -> () | _ :: rest -> lemma_boolean_domain rest

let lemma_conjunction (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (es:list expr)
  : Lemma (requires Scope.scoped_args [] es /\
                    (forall (e:expr). L.mem e es ==> get_sort e == bool_sort))
          (ensures T.truth s bc eq other (App (R.and_decl es) es) ==
                   B.geval_args (T.truth s bc eq other) B.And (L.map B.Atom es)) =
  lemma_boolean_domain es;
  T.lemma_evaluate_core s bc eq other (R.and_decl es) es;
  T.lemma_boolean_arguments s bc eq other es (R.boolean_domain es) B.And

let lemma_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (e result:expr)
  : Lemma (requires Scope.scoped [] e /\ Scope.scoped [] result /\
                    get_sort e == get_sort result /\ rewrite s e == Some result)
          (ensures T.evaluate s bc eq other e == T.evaluate s bc eq other result) =
  match e with
  | App f [condition; a; b] ->
    T.lemma_evaluate_core s bc eq other f [condition; a; b];
    if condition = R.true_expr || condition = R.false_expr then
      T.lemma_cut s bc eq other 1 condition
  | App f [App g args] ->
    (match S.find_recognizer f s.cases with
     | Some c ->
       lemma_recognizer s bc eq other f (App g args);
       T.lemma_boolean s bc (T.evaluate s bc eq other e);
       T.lemma_evaluate_core s bc eq other
         (match result with App h _ -> h | _ -> f) []
     | None ->
       (match S.find_accessor f s.cases with
        | Some _ -> lemma_accessor s bc eq other f g args
        | None -> ()))
  | App f [App g xs; App h ys] ->
    T.lemma_equality s bc eq other (App g xs) (App h ys);
    if g = h then (
      lemma_field_equalities s bc eq other xs ys g.domain;
      lemma_conjunction s bc eq other (field_equalities xs ys))
    else T.lemma_evaluate_core s bc eq other
      (match R.false_expr with App k _ -> k | _ -> f) [];
    T.lemma_boolean s bc (T.evaluate s bc eq other e);
    T.lemma_boolean s bc (T.evaluate s bc eq other result)
  | _ -> ()

#push-options "--z3rlimit_factor 4"
let rec lemma_normalize (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (fuel:nat) (e result:expr)
  : Lemma (requires Scope.scoped [] e /\ normalize s fuel e == Some result)
          (ensures Scope.scoped [] result /\ get_sort result == get_sort e /\
                   T.evaluate s bc eq other e == T.evaluate s bc eq other result)
          (decreases %[fuel; e]) =
  if fuel = 0 then ()
  else
    let next = fuel - 1 in
    let source =
      match e with
      | App f args ->
        let es = Some?.v (normalize_args s next args) in
        lemma_normalize_args s bc eq other next args es f.domain;
        App f es
      | _ -> e in
    assert (T.evaluate s bc eq other e == T.evaluate s bc eq other source);
    let target = match rewrite s source with Some x -> x | None -> source in
    (match rewrite s source with Some _ -> lemma_rewrite s bc eq other source target | None -> ());
    if target <> source then lemma_normalize s bc eq other next target result

and lemma_normalize_args (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (fuel:nat) (xs ys:list expr) (ss:list sort)
  : Lemma (requires Scope.scoped_args [] xs /\ sorts_match xs ss /\
                    normalize_args s fuel xs == Some ys)
          (ensures Scope.scoped_args [] ys /\ sorts_match ys ss /\
                   T.evaluate_arguments s bc eq other xs ss == T.evaluate_arguments s bc eq other ys ss)
          (decreases %[fuel; xs]) =
  match xs, ys, ss with
  | x :: rest, y :: tail, t :: remaining ->
    V.lemma_sort_eq (get_sort x) t;
    lemma_normalize s bc eq other fuel x y;
    V.lemma_sort_eq (get_sort y) t;
    lemma_normalize_args s bc eq other fuel rest tail remaining
  | _, _, _ -> ()
#pop-options

let rec lemma_subject (s:S.checked_schema) (es:list expr)
  : Lemma (requires Scope.scoped_args [] es /\ Some? (subject_of s es))
          (ensures Scope.scoped [] (Some?.v (subject_of s es)))
          (decreases es) =
  match es with
  | [] -> ()
  | App f [_] :: rest ->
    if not (Some? (S.find_recognizer f s.cases)) then lemma_subject s rest
  | _ :: rest -> lemma_subject s rest

let rec lemma_covered (s:S.checked_schema) (subject:expr)
                      (constructors:list func_decl) (es:list expr) (f:func_decl)
  : Lemma (requires covered s subject constructors es /\ L.mem f constructors)
          (ensures has_recognizer s subject f es)
          (decreases constructors) =
  match constructors with
  | [] -> ()
  | c :: rest -> if c <> f then lemma_covered s subject rest es f

let rec lemma_has_recognizer (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (subject:expr) (f:func_decl) (es:list expr)
  : Lemma (requires Scope.scoped [] subject /\ Scope.scoped_args [] es /\
                    V.recognize f (T.evaluate s bc eq other subject) /\
                    has_recognizer s subject f es)
          (ensures B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom es))
          (decreases es) =
  match es with
  | [] -> ()
  | e :: rest ->
    if recognizer_of s subject f e then
      (match e with App g [_] -> lemma_recognizer s bc eq other g subject | _ -> ())
    else lemma_has_recognizer s bc eq other subject f rest

let lemma_exhaustive (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (e:expr)
  : Lemma (requires Scope.scoped [] e /\ exhaustive s e)
          (ensures T.truth s bc eq other e) =
  match e with
  | App f es ->
    lemma_subject s es;
    let subject = Some?.v (subject_of s es) in
    let v = T.evaluate s bc eq other subject in
    (match v with
     | V.Constructor g _ ->
       V.lemma_constructor_member (S.signature s) (get_sort subject) g;
       lemma_covered s subject (V.constructors_of (S.signature s) (get_sort subject)) es g;
       lemma_has_recognizer s bc eq other subject g es
     | V.Scalar _ _ -> ());
    T.lemma_nary s bc eq other f es B.Or
  | _ -> ()

let lemma_selector_head (s:S.checked_schema) (constructor:func_decl)
                        (subject:expr) (index:nat) (e:expr) (rest:list expr)
  : Lemma (requires selectors s constructor subject index (e :: rest))
          (ensures selector_of s constructor subject index e /\
                   selectors s constructor subject (index + 1) rest) = ()

let lemma_index_step (e:expr) (rest:list expr) (n:pos)
  : Lemma (requires n < L.length (e :: rest))
          (ensures L.index (e :: rest) n == L.index rest (n - 1)) = ()

let lemma_selector_shift (s:S.checked_schema) (constructor:func_decl) (subject:expr)
                         (index:nat) (n:pos) (e:expr)
  : Lemma (requires selector_of s constructor subject (index + 1 + (n - 1)) e)
          (ensures selector_of s constructor subject (index + n) e) = ()

let rec lemma_selector_index (s:S.checked_schema) (constructor:func_decl)
                             (subject:expr) (index:nat) (es:list expr) (n:nat)
  : Lemma (requires selectors s constructor subject index es /\ n < L.length es)
          (ensures selector_of s constructor subject (index + n) (L.index es n))
          (decreases es) =
  match es with
  | [] -> ()
  | e :: rest ->
    lemma_selector_head s constructor subject index e rest;
    if n > 0 then begin
      lemma_selector_index s constructor subject (index + 1) rest (n - 1);
      lemma_index_step e rest n;
      lemma_selector_shift s constructor subject index n (L.index rest (n - 1))
    end
    else assert (L.index es n == e)

let lemma_selector_value (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (constructor:func_decl) (subject:expr) (index:nat) (e:expr)
  : Lemma (requires Scope.scoped [] subject /\ Scope.scoped [] e /\
                    V.recognize constructor (T.evaluate s bc eq other subject) /\
                    selector_of s constructor subject index e)
          (ensures index < L.length (V.fields (T.evaluate s bc eq other subject)) /\
                   T.evaluate s bc eq other e ==
                   L.index (V.fields (T.evaluate s bc eq other subject)) index) =
  match e with
  | App f [_] ->
    let r = Some?.v (S.find_accessor f s.cases) in
    lemma_accessor_dispatch s f;
    S.lemma_signature_member s.cases r.matched_case;
    V.lemma_reconstruct (S.signature s) constructor (T.evaluate s bc eq other subject);
    V.lemma_fields_index (S.signature s) constructor.domain
      (V.fields (T.evaluate s bc eq other subject)) index
  | _ -> ()

let lemma_rebuild (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (constructor:func_decl) (subject candidate:expr)
  : Lemma (requires Scope.scoped [] subject /\ Scope.scoped [] candidate /\
                    V.recognize constructor (T.evaluate s bc eq other subject) /\
                    rebuild s constructor subject candidate)
          (ensures T.evaluate s bc eq other candidate == T.evaluate s bc eq other subject) =
  match candidate with
  | App _ args ->
    let v = T.evaluate s bc eq other subject in
    let xs = T.evaluate_arguments s bc eq other args constructor.domain in
    V.lemma_reconstruct (S.signature s) constructor v;
    V.lemma_fields_length (S.signature s) constructor.domain xs;
    V.lemma_fields_length (S.signature s) constructor.domain (V.fields v);
    let at (n:nat)
      : Lemma (n < L.length xs ==> L.index xs n == L.index (V.fields v) n) =
      if n < L.length xs then (
        lemma_arguments_index s bc eq other args constructor.domain n;
        lemma_selector_index s constructor subject 0 args n;
        lemma_selector_value s bc eq other constructor subject n (L.index args n)) in
    FStar.Classical.forall_intro at;
    FStar.List.Tot.Properties.index_extensionality xs (V.fields v)
  | _ -> ()

let lemma_reconstruction (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (guard conclusion:expr)
  : Lemma (requires Scope.scoped [] guard /\ Scope.scoped [] conclusion /\
                    reconstruction s guard conclusion /\ T.truth s bc eq other guard)
          (ensures T.truth s bc eq other conclusion) =
  match guard, conclusion with
  | App tester [subject], App _ [a; b] ->
    let c = Some?.v (S.find_recognizer tester s.cases) in
    lemma_recognizer s bc eq other tester subject;
    if a = subject then lemma_rebuild s bc eq other c.constructor subject b
    else lemma_rebuild s bc eq other c.constructor subject a;
    V.lemma_sort_eq (get_sort a) (get_sort b);
    T.lemma_equality s bc eq other a b
  | _, _ -> ()

let lemma_reconstruction_pair (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (negative conclusion:expr)
  : Lemma (requires Scope.scoped [] negative /\ Scope.scoped [] conclusion /\
                    reconstruction_pair s negative conclusion)
          (ensures T.truth s bc eq other negative || T.truth s bc eq other conclusion) =
  match negative with
  | App negation [guard] ->
    T.lemma_negation s bc eq other negation guard;
    if T.truth s bc eq other guard then lemma_reconstruction s bc eq other guard conclusion
  | _ -> ()

let lemma_guarded_reconstruction (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                 (e:expr)
  : Lemma (requires Scope.scoped [] e /\ guarded_reconstruction s e)
          (ensures T.truth s bc eq other e) =
  match e with
  | App disjunction [a; b] ->
    T.lemma_nary s bc eq other disjunction [a; b] B.Or;
    if reconstruction_pair s a b then lemma_reconstruction_pair s bc eq other a b
    else lemma_reconstruction_pair s bc eq other b a
  | _ -> ()

let lemma_symmetric_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (e:expr)
  : Lemma (requires Scope.scoped [] e /\ symmetric_equality e)
          (ensures T.truth s bc eq other e) =
  match e with
  | App _ [App _ [a; b]; App _ [_; _]] ->
    V.lemma_sort_eq (get_sort b) (get_sort a);
    T.lemma_equality s bc eq other a b;
    T.lemma_equality s bc eq other b a;
    T.lemma_boolean_equality s bc eq other (R.mk_eq_expr a b) (R.mk_eq_expr b a)
  | _ -> ()

let lemma_axiom (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (e:expr)
  : Lemma (requires Scope.scoped [] e /\ axiom s e)
          (ensures T.truth s bc eq other e) =
  if symmetric_equality e then lemma_symmetric_equality s bc eq other e
  else if exhaustive s e then lemma_exhaustive s bc eq other e
  else lemma_guarded_reconstruction s bc eq other e

let lemma_formula (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (axioms:bool) (e:expr) (f:B.skeleton)
  : Lemma (requires Scope.scoped [] e /\ formula s axioms e == Some f)
          (ensures B.geval (T.truth s bc eq other) f == T.truth s bc eq other e) =
  let result = Some?.v (normalize s 64 e) in
  lemma_normalize s bc eq other 64 e result;
  if axioms && axiom s result then lemma_axiom s bc eq other result
  else T.lemma_cut s bc eq other 64 result

let rec lemma_formulas (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (es:list expr) (fs:list B.skeleton)
  : Lemma (requires Scope.scoped_args [] es /\ formulas s es == Some fs)
          (ensures B.geval_args (T.truth s bc eq other) B.And fs == T.truths s bc eq other es)
          (decreases es) =
  match es, fs with
  | e :: rest, f :: tail ->
    lemma_formula s bc eq other false e f;
    lemma_formulas s bc eq other rest tail
  | _, _ -> ()

let lemma_propositional_core (rho:expr -> bool) (bounded_context:bool) (f:B.skeleton)
  : Lemma (requires propositional_core bounded_context f) (ensures B.eval rho f) =
  if shape_equivalence f then (
    match f with
    | B.Eq a b ->
      N.lemma_shape_equal_sound rho 32 (N.normalize false a) (N.normalize false b);
      N.lemma_normalize_sound rho false a;
      N.lemma_normalize_sound rho false b
    | _ -> ())
  else (
  let simplified = N.normalize false f in
  N.lemma_normalize_sound rho false f;
  if simplified = B.Bool true then ()
  else if N.clause_tautology simplified then N.lemma_clause_tautology_sound rho simplified
  else if N.equivalent f (B.Bool true) then N.lemma_equivalent_sound rho f (B.Bool true)
  else (
    B.lemma_unique_mem (B.support simplified);
    B.lemma_check_rows_sound (B.unique (B.support simplified)) (fun _ -> false)
      rho simplified (B.Bool true)))

let lemma_propositional (rho:expr -> bool) (f:B.skeleton)
  : Lemma (requires propositional f) (ensures B.eval rho f) =
  lemma_propositional_core rho false f

let lemma_bounded_propositional (rho:expr -> bool) (f:B.skeleton)
  : Lemma (requires bounded_propositional f) (ensures B.eval rho f) =
  lemma_propositional_core rho true f

(* Typed-root G2: the Sorted truth is a GHOST valuation. The executable
   propositional checks above are sound for every ghost valuation too: the
   Tot soundness lemma is applied to an executable valuation frozen on the
   formula's atoms (B.freeze, a ghost-built Tot lookup table), which agrees
   with the ghost valuation on every atom of the formula (B.lemma_freeze).
   No Ghost->Tot cast of the valuation itself. *)
let lemma_propositional_core_g (sigma:expr -> GTot bool) (bounded_context:bool) (f:B.skeleton)
  : Lemma (requires propositional_core bounded_context f) (ensures B.geval sigma f) =
  lemma_propositional_core (B.freeze sigma (B.support f)) bounded_context f;
  B.lemma_freeze sigma (B.support f) f

let lemma_propositional_g (sigma:expr -> GTot bool) (f:B.skeleton)
  : Lemma (requires propositional f) (ensures B.geval sigma f) =
  lemma_propositional_core_g sigma false f

let lemma_bounded_propositional_g (sigma:expr -> GTot bool) (f:B.skeleton)
  : Lemma (requires bounded_propositional f) (ensures B.geval sigma f) =
  lemma_propositional_core_g sigma true f

let rec lemma_true_member (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (facts:list expr) (e:expr)
  : Lemma (requires T.truths s bc eq other facts /\ L.mem e facts)
          (ensures T.truth s bc eq other e)
          (decreases facts) =
  match facts with [] -> () | f :: rest -> if f <> e then lemma_true_member s bc eq other rest e

let lemma_literals (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (e:expr)
  : Lemma (requires Scope.scoped [] e /\ get_sort e == bool_sort)
          (ensures B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom (literals e)) ==
                   T.truth s bc eq other e) =
  if e = R.false_expr then T.lemma_cut s bc eq other 1 e
  else match e with
  | App f es -> if T.classify f = T.Nary B.Or then T.lemma_nary s bc eq other f es B.Or
  | _ -> ()

let lemma_eliminated (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (units:list expr) (e:expr)
  : Lemma (requires T.truths s bc eq other units /\ eliminated units e /\ T.truth s bc eq other e)
          (ensures False) =
  if L.mem (R.mk_not_expr e) units then (
    lemma_true_member s bc eq other units (R.mk_not_expr e);
    T.lemma_negation s bc eq other R.not_decl e)
  else match e with
  | App f [a] ->
    lemma_true_member s bc eq other units a;
    T.lemma_negation s bc eq other f a
  | _ -> ()

let rec lemma_clausal_disjunction (rho:CS.valuation) (es:list expr)
  : Lemma (CS.clause_holds rho es == B.geval_args rho B.Or (L.map B.Atom es))
          (decreases es) =
  match es with
  | [] -> ()
  | _ :: rest -> lemma_clausal_disjunction rho rest

let lemma_literal_member (rho:expr -> GTot bool) (es:list expr) (e:expr)
  : Lemma (requires L.mem e es /\ rho e)
          (ensures B.geval_args rho B.Or (L.map B.Atom es))
  = FStar.List.Tot.Properties.mem_memP e es;
    CS.lemma_clause_member rho es e;
    lemma_clausal_disjunction rho es

let lemma_resolved (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (units:list expr) (conclusion:expr) (clause:list expr)
  : Lemma (requires T.truths s bc eq other units /\ Scope.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ resolved units conclusion clause /\
                    B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom clause))
          (ensures T.truth s bc eq other conclusion)
  =
  let rho = T.truth s bc eq other in
  let rec member (es:list expr) (e:expr)
    : Lemma (requires resolved units conclusion es /\ L.memP e es)
            (ensures eliminated units e \/ e == conclusion \/ L.mem e (literals conclusion))
            (decreases es) =
    match es with
    | [] -> ()
    | x :: rest -> if x <> e then member rest e in
  let covered (e:expr)
    : Lemma (L.memP e clause /\ rho e ==> rho conclusion) =
    FStar.List.Tot.Properties.mem_memP e clause;
    if L.mem e clause && rho e then (
      member clause e;
      if eliminated units e then lemma_eliminated s bc eq other units e
      else if e <> conclusion then (
        lemma_literal_member (T.truth s bc eq other) (literals conclusion) e;
        lemma_literals s bc eq other conclusion)) in
  FStar.Classical.forall_intro covered;
  lemma_clausal_disjunction rho clause;
  CS.lemma_clause_consequence rho clause conclusion

let lemma_simple_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ Scope.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ simple_consequence facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  if L.mem conclusion facts then lemma_true_member s bc eq other facts conclusion
  else
    let mp =
      match facts with
      | [a; App f [source; target]] ->
        a = source && conclusion = target &&
        (T.classify f = T.Equality bool_sort || T.classify f = T.Implication)
      | _ -> false in
    if mp then (
      match facts with
      | [a; App f [source; target]] ->
        if T.classify f = T.Equality bool_sort then
          T.lemma_boolean_equality s bc eq other source target
        else T.lemma_evaluate_core s bc eq other f [source; target]
      | _ -> ())
    else match facts with
    | [] -> ()
    | c :: units ->
      lemma_literals s bc eq other c;
      lemma_resolved s bc eq other units conclusion (literals c)

let lemma_boolean_consequence_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                 (depth:nat) (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ Scope.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ boolean_consequence_at depth facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  let rec sorted (es:list expr)
    : Lemma (requires T.truths s bc eq other es)
            (ensures Scope.scoped_args [] es /\
                     (forall (e:expr). L.mem e es ==> get_sort e == bool_sort))
            (decreases es) =
    match es with [] -> () | _ :: rest -> sorted rest in
  sorted facts;
  lemma_boolean_domain facts;
  lemma_conjunction s bc eq other facts;
  T.lemma_truths s bc eq other facts;
  let premise = App (R.and_decl facts) facts in
  let boundaries = reflection_boundaries depth facts conclusion in
  T.lemma_cut_with_boundaries s bc eq other boundaries depth premise;
  T.lemma_cut_with_boundaries s bc eq other boundaries depth conclusion;
  lemma_propositional_g (T.truth s bc eq other)
    (B.Implies (T.cut_with_boundaries boundaries depth premise)
               (T.cut_with_boundaries boundaries depth conclusion))

let lemma_boolean_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ Scope.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ boolean_consequence facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  if boolean_consequence_at 2 facts conclusion then
    lemma_boolean_consequence_at s bc eq other 2 facts conclusion
  else if boolean_consequence_at 4 facts conclusion then
    lemma_boolean_consequence_at s bc eq other 4 facts conclusion
  else lemma_boolean_consequence_at s bc eq other 8 facts conclusion

let rec lemma_reconstruction_from (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                  (facts:list expr) (conclusion:expr)
  : Lemma (requires Scope.scoped_args [] facts /\ Scope.scoped [] conclusion /\
                    T.truths s bc eq other facts /\ reconstruction_from s facts conclusion)
          (ensures T.truth s bc eq other conclusion)
          (decreases facts) =
  match facts with
  | [] -> ()
  | f :: rest ->
    if reconstruction s f conclusion then lemma_reconstruction s bc eq other f conclusion
    else lemma_reconstruction_from s bc eq other rest conclusion

let rec lemma_excluded_atoms (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts)
          (ensures not (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom (excluded_atoms facts))))
          (decreases facts) =
  match facts with
  | [] -> ()
  | App f [a] :: rest ->
    lemma_excluded_atoms s bc eq other rest;
    if T.classify f = T.Negation then T.lemma_negation s bc eq other f a
  | _ :: rest -> lemma_excluded_atoms s bc eq other rest

let lemma_exhaustiveness_from (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ exhaustiveness_from s facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  let es = conclusion :: excluded_atoms facts in
  lemma_exhaustive s bc eq other (exclusion_clause facts conclusion);
  lemma_excluded_atoms s bc eq other facts;
  T.lemma_nary s bc eq other (R.or_decl es) es B.Or

let lemma_transport_exclusion (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (equation fact result:expr)
  : Lemma (requires T.truth s bc eq other equation /\ T.truth s bc eq other fact /\
                    transport_exclusion s equation fact == Some result)
          (ensures T.truth s bc eq other result) =
  match equation, fact with
  | App _ [a; b], App negation [App recognizer [subject]] ->
    V.lemma_sort_eq (get_sort b) (get_sort a);
    T.lemma_equality s bc eq other a b;
    let target = if subject = a then b else a in
    T.lemma_negation s bc eq other negation (App recognizer [subject]);
    T.lemma_negation s bc eq other negation (App recognizer [target]);
    lemma_recognizer s bc eq other recognizer subject;
    lemma_recognizer s bc eq other recognizer target
  | _, _ -> ()

let rec lemma_transport_exclusions (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (equation:expr) (facts:list expr)
  : Lemma (requires T.truth s bc eq other equation /\ T.truths s bc eq other facts)
          (ensures T.truths s bc eq other (transport_exclusions s equation facts))
          (decreases facts) =
  match facts with
  | [] -> ()
  | fact :: rest ->
    lemma_transport_exclusions s bc eq other equation rest;
    match transport_exclusion s equation fact with
    | Some result -> lemma_transport_exclusion s bc eq other equation fact result
    | None -> ()

let rec lemma_truths_append (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (xs ys:list expr)
  : Lemma (requires T.truths s bc eq other xs /\ T.truths s bc eq other ys)
          (ensures T.truths s bc eq other (L.append xs ys))
          (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_truths_append s bc eq other rest ys

let rec lemma_equality_exclusions (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                 (equations facts:list expr)
  : Lemma (requires T.truths s bc eq other equations /\ T.truths s bc eq other facts)
          (ensures T.truths s bc eq other (equality_exclusions s equations facts))
          (decreases equations) =
  match equations with
  | [] -> ()
  | equation :: rest ->
    lemma_transport_exclusions s bc eq other equation facts;
    lemma_equality_exclusions s bc eq other rest facts;
    lemma_truths_append s bc eq other
      (transport_exclusions s equation facts) (equality_exclusions s rest facts)

let lemma_normalized_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                 (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ Scope.scoped_args [] facts /\
                    Scope.scoped [] conclusion /\ normalized_consequence s facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  let fs = Some?.v (formulas s facts) in
  let c = Some?.v (formula s true conclusion) in
  lemma_formulas s bc eq other facts fs;
  lemma_formula s bc eq other true conclusion c;
  lemma_propositional_g (T.truth s bc eq other) (B.Implies (B.Nary B.And fs) c)

let lemma_equality_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ Scope.scoped [] conclusion /\
                    equality_consequence s facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  let expanded = equality_exclusions s facts facts in
  lemma_equality_exclusions s bc eq other facts facts;
  if exhaustiveness_from s expanded conclusion then
    lemma_exhaustiveness_from s bc eq other expanded conclusion
  else lemma_normalized_consequence s bc eq other expanded conclusion

let lemma_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ consequence s facts conclusion)
          (ensures T.truth s bc eq other conclusion) =
  if axiom s conclusion then lemma_axiom s bc eq other conclusion
  else if simple_consequence facts conclusion then lemma_simple_consequence s bc eq other facts conclusion
  else if boolean_consequence facts conclusion then
    lemma_boolean_consequence s bc eq other facts conclusion
  else if reconstruction_from s facts conclusion then
    lemma_reconstruction_from s bc eq other facts conclusion
  else if exhaustiveness_from s facts conclusion then
    lemma_exhaustiveness_from s bc eq other facts conclusion
  else if normalized_consequence s facts conclusion then
    lemma_normalized_consequence s bc eq other facts conclusion
  else lemma_equality_consequence s bc eq other facts conclusion
