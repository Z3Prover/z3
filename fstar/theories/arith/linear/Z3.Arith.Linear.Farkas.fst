module Z3.Arith.Linear.Farkas

open FStar.List.Tot
module L = FStar.List.Tot

(* ----------------------------------------------------------------- *)
(* Linear terms over integer coefficients                              *)
(* ----------------------------------------------------------------- *)

(* A variable is just a name (matching how real certificates are
   presented below: Z3's own internal terms are `skoX`, `skoY`, etc.,
   so plain strings are a faithful-enough stand-in for the handful of
   atomic leaves a linear arithmetic literal ever mentions). *)
let rec lemma_msval_append (ms1 ms2:list (int & var)) (rho:var -> int)
  : Lemma (ensures msval (ms1 @ ms2) rho == msval ms1 rho + msval ms2 rho)
          (decreases ms1)
  = match ms1 with
    | [] -> ()
    | (_, _) :: tl -> lemma_msval_append tl ms2 rho

let rec lemma_msval_scale (c:int) (ms:list (int & var)) (rho:var -> int)
  : Lemma (ensures msval (L.map (fun (k, v) -> (c * k, v)) ms) rho == c * msval ms rho)
          (decreases ms)
  = match ms with
    | [] -> ()
    | (_, _) :: tl -> lemma_msval_scale c tl rho

let lemma_eval_add (t1 t2:lin_term) (rho:var -> int)
  : Lemma (ensures eval_term (add2 t1 t2) rho == eval_term t1 rho + eval_term t2 rho)
  = lemma_msval_append t1.mono t2.mono rho

let lemma_eval_scale (c:int) (t:lin_term) (rho:var -> int)
  : Lemma (ensures eval_term (scale c t) rho == c * eval_term t rho)
  = lemma_msval_scale c t.mono rho

let lemma_eval_sub (t1 t2:lin_term) (rho:var -> int)
  : Lemma (ensures eval_term (sub2 t1 t2) rho == eval_term t1 rho - eval_term t2 rho)
  = lemma_eval_add t1 (scale (-1) t2) rho; lemma_eval_scale (-1) t2 rho

(* ----------------------------------------------------------------- *)
(* Raw arithmetic literals and their normalization                    *)
(* ----------------------------------------------------------------- *)

(* The five relations `check_arith_literal` accepts
   (`a.is_le`/`is_lt`/`is_ge`/`is_gt`/`m.is_eq`); every other shape is
   rejected by the real code (`return false`), i.e. is simply not
   representable here. *)
let lemma_normalize_sound (is_pos:bool) (l:raw_lit) (rho:var -> int)
  : Lemma (requires l.rl == Eqr ==> effective_pos is_pos l)
          (ensures assumed is_pos l rho <==> atom_holds (normalize is_pos l) rho)
  = lemma_eval_sub l.a0 l.a1 rho; lemma_eval_sub l.a1 l.a0 rho;
    (* Force the same case split `normalize` itself makes, so the SMT
       encoding sees the actual branch taken instead of an opaque
       inductive value. *)
    match l.rl with
    | Eqr -> ()
    | Le  -> ()
    | Lt  -> ()
    | Ge  -> ()
    | Gt  -> ()

(* ----------------------------------------------------------------- *)
(* Farkas combinations                                                 *)
(* ----------------------------------------------------------------- *)

(* One contribution to a Farkas combination: a normalized atom and the
   integer coefficient `check_arith_proof` claims for it (already
   scaled to clear denominators, as the real code does). *)
let rec lemma_combined_sign (cert:list cert_entry) (rho:var -> int)
  : Lemma (requires all_wf cert /\ all_hold cert rho)
          (ensures (if any_strict cert then eval_term (combined_term cert) rho < 0
                    else eval_term (combined_term cert) rho <= 0))
          (decreases cert)
  = match cert with
    | [] -> ()
    | e :: tl ->
      lemma_combined_sign tl rho;
      lemma_eval_add (scale e.c e.a.term) (combined_term tl) rho;
      lemma_eval_scale e.c e.a.term rho

(* ----------------------------------------------------------------- *)
(* The headline soundness theorem                                     *)
(* ----------------------------------------------------------------- *)

(* What `check_arith_proof`'s final step checks: the combined term's
   evaluation is *the same numeral `k`, for every environment* (the
   semantic content of "`th_rewriter` simplifies `sum` down to a
   numeral" -- a term whose value does not depend on any variable
   assignment at all), and that numeral's sign contradicts what
   `lemma_combined_sign` guarantees for any truly-satisfying `rho`. *)
let lemma_farkas_unsat (cert:list cert_entry) (k:int)
  : Lemma (requires all_wf cert /\ is_refuting_constant cert k)
          (ensures forall (rho:var -> int). ~(all_hold cert rho))
  = FStar.Classical.forall_intro (fun (rho:var -> int) ->
      Classical.move_requires (lemma_combined_sign cert) rho)

(* A pointwise corollary (useful when a single `rho` is already fixed,
   e.g. when deriving `False` from a hypothetical satisfying
   assignment, rather than universally quantifying as above). *)
let lemma_farkas_refutes (cert:list cert_entry) (k:int) (rho:var -> int)
  : Lemma (requires all_wf cert /\ all_hold cert rho /\ is_refuting_constant cert k)
          (ensures False)
  = lemma_combined_sign cert rho

(* ----------------------------------------------------------------- *)
(* An executable decision procedure: `farkas_decide`                  *)
(* ----------------------------------------------------------------- *)

(* `lemma_farkas_unsat`/`lemma_farkas_refutes` above are *checkers of a
   supplied witness* `k`: they show a claimed refuting constant really
   does refute, but something still has to produce `k` (and show the
   variable coefficients really do all cancel to 0) in the first
   place. The real `check_arith_proof` does this itself, by actually
   running `th_rewriter` over the accumulated symbolic `sum` after
   every literal and inspecting whether the result is a bare numeral.
   This section ports *that* -- a genuinely executable "collect like
   terms, then check every variable's coefficient is 0" decision
   procedure -- and proves it exactly as sound as the witness-checking
   lemmas above, so nothing has to be taken on faith: `farkas_decide`
   below is a total function from a certificate to `option int`, and
   whenever it returns `Some k`, `all_hold cert rho` is refutable for
   every `rho`, with no separately-supplied witness. This is also
   precisely the pure spec `theories/arith/linear/Z3.Arith.Linear.PulseChecker.fst`'s imperative Pulse
   `fn` is proved to compute. *)

(* A running "collected polynomial": an association list from `var`
   to its (already-summed) coefficient. `lookup`/`remove_var` are the
   two primitives `insert_mono` needs; both are plain structural
   recursions with no well-formedness invariant assumed (duplicate
   `var` entries are tolerated by every lemma below, even though
   `insert_mono`/`collect` never themselves introduce one). *)
let rec lemma_lookup_remove (v:var) (tbl:list (int & var)) (rho:var -> int)
  : Lemma (ensures msval tbl rho ==
                   (match lookup v tbl with
                    | None -> 0
                    | Some c0 -> c0 * rho v) + msval (remove_var v tbl) rho)
          (decreases tbl)
  = match tbl with
    | [] -> ()
    | (_, v') :: tl -> if v' = v then () else lemma_lookup_remove v tl rho

(* Add one monomial `c * v` into a running table, merging with any
   existing entry for `v` (dropping the entry entirely if the merged
   coefficient cancels to 0, matching `th_rewriter`'s own behavior of
   never leaving an explicit `0 * v` term around). *)
let lemma_insert_mono (c:int) (v:var) (tbl:list (int & var)) (rho:var -> int)
  : Lemma (ensures msval (insert_mono c v tbl) rho == c * rho v + msval tbl rho)
  = lemma_lookup_remove v tbl rho

(* Fold an entire monomial list into a running table, one `insert_mono`
   at a time -- this is what `collect` below drives one `cert_entry`'s
   worth of (already-scaled) monomials through. *)
let rec lemma_collect (ms:list (int & var)) (tbl:list (int & var)) (rho:var -> int)
  : Lemma (ensures msval (collect ms tbl) rho == msval ms rho + msval tbl rho)
          (decreases ms)
  = match ms with
    | [] -> ()
    | (c, v) :: tl ->
      lemma_insert_mono c v tbl rho;
      lemma_collect tl (insert_mono c v tbl) rho

(* Decidable (`bool`) mirrors of `wf_entry`/`any_strict`/`all_wf`,
   used so `farkas_fold` below can branch on them directly (Pulse
   cannot branch on a `prop`); each is proved logically equivalent to
   its `prop` counterpart above, so every lemma already proved in
   terms of the `prop` versions transfers unchanged. *)
let lemma_wf_entry_b (e:cert_entry)
  : Lemma (ensures wf_entry_b e <==> wf_entry e)
  = ()

let rec lemma_all_wf_b (cert:list cert_entry)
  : Lemma (ensures all_wf_b cert <==> all_wf cert)
  = match cert with
    | [] -> ()
    | _ :: tl -> lemma_all_wf_b tl

let rec lemma_any_strict_b (cert:list cert_entry)
  : Lemma (ensures any_strict_b cert <==> any_strict cert)
  = match cert with
    | [] -> ()
    | _ :: tl -> lemma_any_strict_b tl


(* The unconditional accumulator fold's result, as a record (rather
   than an anonymous tuple) so every lemma below can refer to its
   three components via plain field projection -- which F*'s SMT
   encoding unfolds through recursive-function calls far more
   reliably than a `let (a, b, c) = ...` tuple destructuring of a
   recursive call's result, which (empirically, in this file) the SMT
   encoding would not automatically relate to the callee's own
   recursive unfolding. *)
let lemma_fold_raw_cons (e:cert_entry) (tl:list cert_entry) (tbl:list (int & var)) (k:int) (strict:bool)
  : Lemma (ensures fold_raw (e :: tl) tbl k strict ==
                   fold_raw tl (collect (L.map (fun (c0, v) -> (e.c * c0, v)) e.a.term.mono) tbl)
                                (k + e.c * e.a.term.cst) (strict || any_strict_b1 e))
  = assert_norm (fold_raw (e :: tl) tbl k strict ==
                 fold_raw tl (collect (L.map (fun (c0, v) -> (e.c * c0, v)) e.a.term.mono) tbl)
                              (k + e.c * e.a.term.cst) (strict || any_strict_b1 e))

(* One per-`rho` fact bundling exactly what the inductive step of
   `lemma_fold_raw` needs: how folding one (coefficient-scaled)
   entry's monomials into `tbl0` changes its value. Stated as a single
   dedicated lemma (rather than inline, sequenced `Lemma` calls inside
   a `forall_intro` closure) because `forall_intro` generalizes only
   the *stated* postcondition of the closure it's given, not whatever
   incidental local facts a multi-step sequenced proof happens to
   establish along the way. *)
#push-options "--z3rlimit 50"
let lemma_step_rho (e:cert_entry) (tbl0:list (int & var)) (tl:list cert_entry) (rho:var -> int)
  : Lemma (ensures msval (collect (L.map (fun (c0, v) -> (e.c * c0, v)) e.a.term.mono) tbl0) rho
                   + e.c * e.a.term.cst + eval_term (combined_term tl) rho
                   == msval tbl0 rho + eval_term (combined_term (e :: tl)) rho)
  = let scaled = L.map (fun (c0, v) -> (e.c * c0, v)) e.a.term.mono in
    lemma_collect scaled tbl0 rho;
    lemma_msval_scale e.c e.a.term.mono rho;
    lemma_eval_scale e.c e.a.term rho;
    lemma_eval_add (scale e.c e.a.term) (combined_term tl) rho;
    assert (msval (collect scaled tbl0) rho == e.c * msval e.a.term.mono rho + msval tbl0 rho);
    assert (eval_term e.a.term rho == e.a.term.cst + msval e.a.term.mono rho);
    assert (eval_term (combined_term (e :: tl)) rho ==
            e.c * eval_term e.a.term rho + eval_term (combined_term tl) rho);
    ()
#pop-options

(* The resulting table/constant/strict-flag triple faithfully
   represents, for the given valuation `rho`, the value of
   `combined_term cert` added onto the starting accumulator, and the
   strict-flag is exactly `any_strict_b cert` combined with the
   starting flag -- unconditionally, regardless of well-formedness.
   (`rho` is taken as an explicit parameter, rather than universally
   quantified inside `ensures`, purely so each recursive/base case can
   be proved by a short, direct chain of lemma applications at that
   one `rho` -- callers needing the "for every `rho`" form get it via
   `FStar.Classical.forall_intro`, as `lemma_farkas_decide_sound`
   below does.) *)
let rec lemma_fold_raw (cert:list cert_entry) (tbl0:list (int & var)) (k0:int) (strict0:bool) (rho:var -> int)
  : Lemma (ensures (fold_raw cert tbl0 k0 strict0).fstrict == (strict0 || any_strict_b cert) /\
                    msval (fold_raw cert tbl0 k0 strict0).ftbl rho + (fold_raw cert tbl0 k0 strict0).fk ==
                    msval tbl0 rho + k0 + eval_term (combined_term cert) rho)
          (decreases cert)
  = match cert with
    | [] -> ()
    | e :: tl ->
      let scaled = L.map (fun (c0, v) -> (e.c * c0, v)) e.a.term.mono in
      let tbl' = collect scaled tbl0 in
      let k' = k0 + e.c * e.a.term.cst in
      let strict' = strict0 || any_strict_b1 e in
      lemma_step_rho e tbl0 tl rho;
      lemma_fold_raw tl tbl' k' strict' rho;
      lemma_fold_raw_cons e tl tbl0 k0 strict0;
      assert ((fold_raw tl tbl' k' strict').fstrict == (strict' || any_strict_b tl));
      assert (msval (fold_raw tl tbl' k' strict').ftbl rho + (fold_raw tl tbl' k' strict').fk ==
              msval tbl' rho + k' + eval_term (combined_term tl) rho);
      ()

(* The final check: every variable's collected coefficient must be
   exactly 0 (the combination is a bare numeral `k`), with the usual
   strict/non-strict sign requirement on that numeral. *)
let rec lemma_all_zero (tbl:list (int & var)) (rho:var -> int)
  : Lemma (requires all_zero tbl) (ensures msval tbl rho == 0)
  = match tbl with
    | [] -> ()
    | (_, _) :: tl -> lemma_all_zero tl rho

(* `farkas_fold` layers the well-formedness gate (checked once, over
   the whole certificate, via `all_wf_b`) on top of the unconditional
   `fold_raw`: `None` exactly when `all_wf_b cert` is false, matching
   `check_arith_literal`'s own `return false` on any malformed
   literal. *)
let lemma_farkas_decide_sound (cert:list cert_entry) (rho:var -> int)
  : Lemma (requires Some? (farkas_decide cert) /\ all_hold cert rho)
          (ensures False)
  = lemma_fold_raw cert [] 0 false rho;
    lemma_all_wf_b cert;
    lemma_any_strict_b cert;
    let r = fold_raw cert [] 0 false in
    lemma_all_zero r.ftbl rho;
    (* `eval_term (combined_term cert) rho == r.fk` (from `lemma_fold_raw`
       plus `lemma_all_zero`, both at this one `rho`), combined with
       `lemma_combined_sign`'s per-`rho` sign bound for a well-formed,
       all-holding certificate, directly contradicts `farkas_decide`'s
       own sign check on `r.fk` -- no universally-quantified
       `is_refuting_constant` witness is needed here, since both facts
       are already pinned to the same concrete `rho`. *)
    lemma_all_wf_b cert;
    assert (all_wf cert);
    lemma_combined_sign cert rho
