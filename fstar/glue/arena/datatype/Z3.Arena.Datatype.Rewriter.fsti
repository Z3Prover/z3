module Z3.Arena.Datatype.Rewriter

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module U = FStar.UInt32

type node = {
  id:U.t; op:U.t; sort:U.t; kind:U.t; decl:U.t; arity:U.t;
  arg0:U.t; arg1:U.t; constructor:U.t; constructor_arity:U.t;
  accessor:U.t; field:U.t; field_sort:U.t; domain:U.t;
  count:U.t; sole:U.t; selected:U.t; signature:bool;
}
type request = { source:node; a:node; r:node; base:node; v:node; selected:node }
let valid (n:node) = U.lt n.id 3758096384ul
let datatype (n:node) = valid n && n.kind = 1ul && U.gt n.count 0ul
let input (p:request) =
  valid p.source && p.source.signature && datatype p.a &&
  p.source.arg0 = p.a.id && p.source.domain = p.a.sort
let rec_input (p:request) =
  input p && p.source.kind = 0ul && p.source.arity = 1ul
let accessor_input (p:request) =
  input p && p.source.op = 3ul && p.source.arity = 1ul &&
  p.source.sort = p.source.field_sort && U.lt p.source.field p.source.constructor_arity
let update_input (p:request) =
  input p && p.source.op = 4ul && p.source.kind = 1ul && p.source.arity = 2ul &&
  p.source.sort = p.a.sort && valid p.v && p.source.arg1 = p.v.id &&
  p.v.sort = p.source.field_sort && U.lt p.source.field p.source.constructor_arity
let constructor (n:node) =
  datatype n && n.op = 5ul && n.signature && n.decl = n.constructor &&
  n.arity = n.constructor_arity && n.domain = n.sort
let updated (p:request) =
  p.a.op = 4ul && p.a.signature && p.a.arity = 2ul &&
  p.a.domain = p.a.sort && datatype p.base && p.base.sort = p.a.sort &&
  p.a.arg0 = p.base.id && valid p.v && p.a.arg1 = p.v.id &&
  p.v.sort = p.a.field_sort && U.lt p.a.field p.a.constructor_arity
let single_update (p:request) =
  updated p && p.a.count = 1ul && p.a.sole = p.source.constructor &&
  p.a.constructor = p.source.constructor && p.a.constructor_arity = p.source.constructor_arity
let equality_input (p:request) =
  valid p.source && p.source.signature && p.source.op = 6ul &&
  p.source.kind = 0ul && p.source.arity = 2ul &&
  constructor p.a && constructor p.r && p.a.sort = p.r.sort &&
  p.source.arg0 = p.a.id && p.source.arg1 = p.r.id
let applicable (p:request) (rule:U.t) =
  if rule = 1ul then rec_input p && p.source.op = 1ul
  else if rule = 2ul then rec_input p && p.source.op = 2ul &&
    p.a.count = 1ul && p.a.sole = p.source.constructor
  else if rule = 3ul then rec_input p && p.source.op = 2ul && updated p
  else if rule = 4ul then rec_input p && p.source.op = 2ul && constructor p.a
  else if rule = 5ul then accessor_input p && constructor p.a &&
    p.source.constructor = p.a.constructor && p.source.constructor_arity = p.a.arity &&
    valid p.selected && p.selected.id = p.a.selected && p.selected.sort = p.source.sort
  else if rule = 6ul then accessor_input p && single_update p &&
    p.source.accessor = p.a.accessor && p.source.field = p.a.field
  else if rule = 7ul then accessor_input p && single_update p &&
    p.source.accessor <> p.a.accessor && p.source.field <> p.a.field
  else if rule = 8ul then update_input p && constructor p.a &&
    p.source.constructor = p.a.constructor && p.source.constructor_arity = p.a.arity
  else if rule = 9ul then update_input p && constructor p.a && p.source.constructor <> p.a.constructor
  else if rule = 10ul then equality_input p && p.a.constructor <> p.r.constructor
  else if rule = 11ul then equality_input p && p.a.constructor = p.r.constructor && p.a.arity = p.r.arity
  else false
let classify (p:request) : r:U.t{r = 0ul \/ applicable p r} =
  if applicable p 1ul then 1ul else if applicable p 2ul then 2ul
  else if applicable p 3ul then 3ul else if applicable p 4ul then 4ul
  else if applicable p 5ul then 5ul else if applicable p 6ul then 6ul
  else if applicable p 7ul then 7ul else if applicable p 8ul then 8ul
  else if applicable p 9ul then 9ul else if applicable p 10ul then 10ul
  else if applicable p 11ul then 11ul else 0ul

noeq type value (#b:Type0) = { tag:U.t; size:nat; fields:nat -> GTot b }
let same (#b:Type0) (v w:value #b) : GTot prop =
  v.tag == w.tag /\ v.size == w.size /\ (forall j. j < v.size ==> v.fields j == w.fields j)
let update (#b:Type0) (v:value #b) (target:U.t) (field:nat) (new_value:b) : GTot (value #b) =
  if v.tag = target then { v with fields = fun j -> if j = field then new_value else v.fields j } else v
let recognize (#b:Type0) (v:value #b) (target:U.t) : GTot bool = v.tag = target
let symbolic (#b:Type0) (v:value #b) (decl:U.t) (association:U.t -> GTot U.t) : GTot bool =
  v.tag = association decl
let project (#b:Type0) (v:value #b) (target:U.t) (field:nat) (fallback:b) : GTot b =
  if v.tag = target && field < v.size then v.fields field else fallback
let faithful_constructor (#b:Type0) (n:node) (av:U.t -> GTot (value #b))
                         (scalar:U.t -> GTot b) (args:U.t -> nat -> GTot U.t) : GTot prop =
  constructor n ==> (av n.id).tag == n.constructor /\ (av n.id).size == U.v n.arity /\
    (forall j. j < U.v n.arity ==> (av n.id).fields j == scalar (args n.id j))
let faithful (#b:Type0) (p:request) (av:U.t -> GTot (value #b))
             (scalar:U.t -> GTot b) (args:U.t -> nat -> GTot U.t) : GTot prop =
  faithful_constructor p.a av scalar args /\ faithful_constructor p.r av scalar args /\
  (p.a.count = 1ul ==> (av p.a.id).tag == p.a.sole /\ (av p.a.id).size == U.v p.a.constructor_arity) /\
  (updated p ==> same (av p.a.id) (update (av p.base.id) p.a.constructor (U.v p.a.field) (scalar p.v.id))) /\
  (U.lt p.source.field p.a.arity ==> args p.a.id (U.v p.source.field) == p.a.selected)
val lemma_canonical (#b:Type0) (p:request) (av:U.t -> GTot (value #b)) (association:U.t -> GTot U.t)
  : Lemma (requires applicable p 1ul /\ association p.source.decl == p.source.constructor)
          (ensures symbolic (av p.a.id) p.source.decl association == recognize (av p.a.id) p.source.constructor)
val lemma_recognize (#b:Type0) (p:request) (r:U.t) (av:U.t -> GTot (value #b))
                    (scalar:U.t -> GTot b) (args:U.t -> nat -> GTot U.t)
  : Lemma (requires applicable p r /\ (r = 2ul \/ r = 3ul \/ r = 4ul) /\ faithful p av scalar args)
          (ensures recognize (av p.a.id) p.source.constructor ==
            (if r = 2ul then true else if r = 3ul then recognize (av p.base.id) p.source.constructor
             else p.a.constructor = p.source.constructor))
val lemma_project (#b:Type0) (p:request) (r:U.t) (av:U.t -> GTot (value #b))
                  (scalar:U.t -> GTot b) (args:U.t -> nat -> GTot U.t) (fallback:b)
  : Lemma (requires applicable p r /\ (r = 5ul \/ r = 6ul \/ r = 7ul) /\ faithful p av scalar args)
          (ensures project (av p.a.id) p.source.constructor (U.v p.source.field) fallback ==
            (if r = 5ul then scalar p.selected.id else if r = 6ul then scalar p.v.id
             else project (av p.base.id) p.source.constructor (U.v p.source.field) fallback))
val lemma_update (#b:Type0) (p:request) (r:U.t) (av:U.t -> GTot (value #b))
                 (scalar:U.t -> GTot b) (args:U.t -> nat -> GTot U.t)
  : Lemma (requires applicable p r /\ (r = 8ul \/ r = 9ul) /\ faithful p av scalar args)
          (ensures
            (if r = 8ul then
              (update (av p.a.id) p.source.constructor (U.v p.source.field) (scalar p.v.id)).tag == p.a.constructor /\
              (update (av p.a.id) p.source.constructor (U.v p.source.field) (scalar p.v.id)).size == U.v p.a.arity /\
              (forall j. j < U.v p.a.arity ==>
                (update (av p.a.id) p.source.constructor (U.v p.source.field) (scalar p.v.id)).fields j ==
                  (if j = U.v p.source.field then scalar p.v.id else scalar (args p.a.id j)))
             else same (update (av p.a.id) p.source.constructor (U.v p.source.field) (scalar p.v.id)) (av p.a.id)))
val lemma_equality (#b:Type0) (p:request) (r:U.t) (av:U.t -> GTot (value #b))
                   (scalar:U.t -> GTot b) (args:U.t -> nat -> GTot U.t)
  : Lemma (requires applicable p r /\ (r = 10ul \/ r = 11ul) /\ faithful p av scalar args)
          (ensures (same (av p.a.id) (av p.r.id)) <==>
            (r = 11ul /\ (forall j. j < U.v p.a.arity ==> scalar (args p.a.id j) == scalar (args p.r.id j))))
