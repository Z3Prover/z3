module Z3.Arith.Swine.Search

(* Checked by the parent WSL F* session. Small logical kernel for private phasing.
   Formula predicates range over ORIGINAL valuations; the private Boolean
   is represented separately and is existentially forgotten. *)
#set-options "--fuel 1 --ifuel 0 --z3rlimit 10"

let valid (#a:Type) (lemma:a -> prop) : prop =
  forall (v:a). lemma v

let unsat (#a:Type) (formula:a -> prop) : prop =
  forall (v:a). ~(formula v)

let private_extension (#a:Type) (formula box:a -> prop) (v:a) (phase:bool) : prop =
  formula v /\ (phase ==> box v)

val phase_false_preserves (#a:Type) (formula box:a -> prop) (v:a)
  : Lemma (private_extension formula box v false <==> formula v)

val existential_erasure (#a:Type) (formula box:a -> prop) (v:a)
  : Lemma ((exists (phase:bool). private_extension formula box v phase)
           <==> formula v)

val global_lemma_preserves (#a:Type) (formula lemma:a -> prop) (v:a)
  : Lemma (requires valid lemma)
          (ensures (formula v /\ lemma v) <==> formula v)

val unsat_after_valid_lemma (#a:Type) (formula lemma:a -> prop)
  : Lemma (requires valid lemma /\ unsat (fun v -> formula v /\ lemma v))
          (ensures unsat formula)

val block_private_phase (#a:Type) (formula box:a -> prop) (v:a)
  : Lemma ((exists (phase:bool).
               private_extension formula box v phase /\ phase == false)
           <==> formula v)

val witness_not_unsat (#a:Type) (formula:a -> prop) (w:a)
  : Lemma (requires formula w) (ensures ~(unsat formula))

val bounded_unsat_is_not_original_unsat ()
  : Lemma (unsat (fun (v:int) -> v == 11 /\ -10 <= v /\ v <= 10) /\
           ~(unsat (fun (v:int) -> v == 11)))

val rejected_candidate_is_not_unsat ()
  : Lemma ((2 <> 3) /\ ~(unsat (fun (v:int) -> v == 2)))

val private_independent_core (#a:Type) (formula core:a -> prop)
  : Lemma (requires (forall (v:a). formula v ==> core v) /\ unsat core)
          (ensures unsat formula)
