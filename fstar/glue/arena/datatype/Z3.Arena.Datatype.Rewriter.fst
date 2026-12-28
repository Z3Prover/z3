module Z3.Arena.Datatype.Rewriter

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module U = FStar.UInt32

let lemma_canonical (#b:Type0) (p:request) (av:U.t -> GTot (value #b)) (association:U.t -> GTot U.t)
  : Lemma (requires applicable p 1ul /\ association p.source.decl == p.source.constructor)
          (ensures symbolic (av p.a.id) p.source.decl association == recognize (av p.a.id) p.source.constructor) = ()
let lemma_recognize (#b:Type0) (p:request) (r:U.t) (av:U.t -> GTot (value #b))
                    (scalar:U.t -> GTot b) (args:U.t -> nat -> GTot U.t)
  : Lemma (requires applicable p r /\ (r = 2ul \/ r = 3ul \/ r = 4ul) /\ faithful p av scalar args)
          (ensures recognize (av p.a.id) p.source.constructor ==
            (if r = 2ul then true else if r = 3ul then recognize (av p.base.id) p.source.constructor
             else p.a.constructor = p.source.constructor)) =
  if r = 2ul then () else if r = 3ul then () else ()
let lemma_project (#b:Type0) (p:request) (r:U.t) (av:U.t -> GTot (value #b))
                  (scalar:U.t -> GTot b) (args:U.t -> nat -> GTot U.t) (fallback:b)
  : Lemma (requires applicable p r /\ (r = 5ul \/ r = 6ul \/ r = 7ul) /\ faithful p av scalar args)
          (ensures project (av p.a.id) p.source.constructor (U.v p.source.field) fallback ==
            (if r = 5ul then scalar p.selected.id else if r = 6ul then scalar p.v.id
             else project (av p.base.id) p.source.constructor (U.v p.source.field) fallback)) =
  if r = 5ul then () else if r = 6ul then () else ()
let lemma_update (#b:Type0) (p:request) (r:U.t) (av:U.t -> GTot (value #b))
                 (scalar:U.t -> GTot b) (args:U.t -> nat -> GTot U.t)
  : Lemma (requires applicable p r /\ (r = 8ul \/ r = 9ul) /\ faithful p av scalar args)
          (ensures
            (if r = 8ul then
              (update (av p.a.id) p.source.constructor (U.v p.source.field) (scalar p.v.id)).tag == p.a.constructor /\
              (update (av p.a.id) p.source.constructor (U.v p.source.field) (scalar p.v.id)).size == U.v p.a.arity /\
              (forall j. j < U.v p.a.arity ==>
                (update (av p.a.id) p.source.constructor (U.v p.source.field) (scalar p.v.id)).fields j ==
                  (if j = U.v p.source.field then scalar p.v.id else scalar (args p.a.id j)))
             else same (update (av p.a.id) p.source.constructor (U.v p.source.field) (scalar p.v.id)) (av p.a.id))) =
  if r = 8ul then () else ()
let lemma_equality (#b:Type0) (p:request) (r:U.t) (av:U.t -> GTot (value #b))
                   (scalar:U.t -> GTot b) (args:U.t -> nat -> GTot U.t)
  : Lemma (requires applicable p r /\ (r = 10ul \/ r = 11ul) /\ faithful p av scalar args)
          (ensures (same (av p.a.id) (av p.r.id)) <==>
            (r = 11ul /\ (forall j. j < U.v p.a.arity ==> scalar (args p.a.id j) == scalar (args p.r.id j)))) =
  if r = 10ul then () else ()
