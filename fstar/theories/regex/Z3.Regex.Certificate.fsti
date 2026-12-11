module Z3.Regex.Certificate

module A = Z3.Util.PredicateAlgebra
module T = Z3.Regex.TransitionTerm
module R = Z3.Regex.Semantics

noeq type system (p:Type) (s:eqtype) = {
  nullable : s -> bool;
  derivative : s -> T.term p s
}

(* These are the semantic obligations for the supplied state implementation,
   not assumptions about a producer, a union-find, or an accepted certificate. *)
let system_sound (#p:Type) (#a #s:eqtype) (alg:A.algebra p a)
    (sys:system p s) (language:s -> R.lang a) : prop =
  (forall q. R.mem [] (language q) <==> sys.nullable q) /\
  (forall q x w. R.mem (x :: w) (language q) <==>
    R.mem w (language (T.eval alg.holds (sys.derivative q) x)))

type row (s:Type) = {
  state : s;
  label : nat
}

type certificate (s:Type) = list (row s)

let rec class_of (#s:eqtype) (cert:certificate s) (q:s)
  : Tot (option nat) (decreases cert) =
  match cert with
  | [] -> None
  | e :: rest -> if q = e.state then Some e.label else class_of rest q

let rec representative (#s:Type) (cert:certificate s) (label:nat)
  : Tot (option s) (decreases cert) =
  match cert with
  | [] -> None
  | e :: rest -> if label = e.label then Some e.state else representative rest label

(* Equality needs no certificate entry. Missing nonidentical successors fail. *)
let related (#s:eqtype) (cert:certificate s) (q r:s) : bool =
  q = r ||
  (match class_of cert q, class_of cert r with
   | Some i, Some j -> i = j
   | _ -> false)

val lemma_related_symm (#s:eqtype) (cert:certificate s) (q r:s)
  : Lemma (related cert q r == related cert r q)

val lemma_related_trans (#s:eqtype) (cert:certificate s) (q r t:s)
  : Lemma (requires related cert q r /\ related cert r t)
          (ensures related cert q t)

let transitions_agree (#p #a:Type) (#s:eqtype) (alg:A.algebra p a)
    (is_empty:p -> bool) (sys:system p s) (cert:certificate s) (q r:s) : bool =
  T.check alg is_empty (fun pair -> related cert (fst pair) (snd pair)) alg.top
    (T.lift_binary (fun l r -> (l, r)) (sys.derivative q) (sys.derivative r))

val lemma_transitions_agree (#p #a:Type) (#s:eqtype) (alg:A.algebra p a)
    (is_empty:p -> bool) (sys:system p s) (cert:certificate s) (q r:s) (x:a)
  : Lemma (requires A.valid alg /\ A.empty_sound alg is_empty /\
                   transitions_agree alg is_empty sys cert q r)
          (ensures related cert (T.eval alg.holds (sys.derivative q) x)
                                (T.eval alg.holds (sys.derivative r) x))

let check_state (#p #a:Type) (#s:eqtype) (alg:A.algebra p a)
    (is_empty:p -> bool) (sys:system p s) (cert:certificate s)
    (label:nat) (q:s) : bool =
  class_of cert q = Some label &&
  (match representative cert label with
   | None -> false
   | Some r ->
     sys.nullable q = sys.nullable r &&
     transitions_agree alg is_empty sys cert q r)

let rec check_rows (#p #a:Type) (#s:eqtype) (alg:A.algebra p a)
    (is_empty:p -> bool) (sys:system p s) (cert rows:certificate s)
  : Tot bool (decreases rows) =
  match rows with
  | [] -> true
  | e :: rest ->
    check_state alg is_empty sys cert e.label e.state &&
    check_rows alg is_empty sys cert rest

(* false rejects this certificate; it is not an inequivalence judgment. *)
let check_equivalence (#p #a:Type) (#s:eqtype) (alg:A.algebra p a)
    (is_empty:p -> bool) (sys:system p s) (q r:s) (cert:certificate s) : bool =
  related cert q r && check_rows alg is_empty sys cert cert

val lemma_checked_lookup (#p #a:Type) (#s:eqtype) (alg:A.algebra p a)
    (is_empty:p -> bool) (sys:system p s) (cert rows:certificate s) (q:s) (k:nat)
  : Lemma (requires check_rows alg is_empty sys cert rows /\ class_of rows q == Some k)
          (ensures check_state alg is_empty sys cert k q)


val lemma_checked_progress (#p #a:Type) (#s:eqtype) (alg:A.algebra p a)
    (is_empty:p -> bool) (sys:system p s) (cert:certificate s) (q r:s) (x:a)
  : Lemma (requires A.valid alg /\ A.empty_sound alg is_empty /\
                   check_rows alg is_empty sys cert cert /\ related cert q r)
          (ensures sys.nullable q == sys.nullable r /\
                   related cert (T.eval alg.holds (sys.derivative q) x)
                                (T.eval alg.holds (sys.derivative r) x))

val lemma_checked_null (#p #a:Type) (#s:eqtype) (alg:A.algebra p a)
    (is_empty:p -> bool) (sys:system p s) (cert:certificate s) (q r:s)
  : Lemma (requires check_rows alg is_empty sys cert cert /\ related cert q r)
          (ensures sys.nullable q == sys.nullable r)

val lemma_related_language (#p:Type) (#a #s:eqtype) (alg:A.algebra p a)
    (is_empty:p -> bool) (sys:system p s) (language:s -> R.lang a)
    (cert:certificate s) (q r:s) (w:list a)
  : Lemma (requires A.valid alg /\ A.empty_sound alg is_empty /\
                   system_sound alg sys language /\
                   check_rows alg is_empty sys cert cert /\ related cert q r)
          (ensures R.mem w (language q) <==> R.mem w (language r))


val lemma_check_equivalence_sound (#p:Type) (#a #s:eqtype) (alg:A.algebra p a)
    (is_empty:p -> bool) (sys:system p s) (language:s -> R.lang a)
    (q r:s) (cert:certificate s)
  : Lemma (requires A.valid alg /\ A.empty_sound alg is_empty /\
                   system_sound alg sys language /\
                   check_equivalence alg is_empty sys q r cert)
          (ensures R.equiv (language q) (language r))
