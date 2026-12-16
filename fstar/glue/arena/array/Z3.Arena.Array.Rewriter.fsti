module Z3.Arena.Array.Rewriter

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module U = FStar.UInt32
module I = FStar.Int32

type node = {
  id: U.t; op: U.t; sort: U.t; kind: U.t; dims: U.t;
  domain: U.t; domain_kind: U.t; range: U.t; range_kind: U.t;
  domain2: U.t; domain2_kind: U.t;
  arity: U.t; parameters: U.t; arg0: U.t; arg1: U.t; arg2: U.t; last: U.t;
  number: I.t; number_valid: bool;
  function_id: U.t; function_arity: U.t; function_domain: U.t; function_domain2: U.t; function_range: U.t;
  function_op: U.t;
}
type request = {
  source: node; a: node; i: node; v: node; base: node; si: node; sv: node;
  other0: node; other1: node;
  deep0: node; deep1: node; deep2: node;
  j: node; sj: node; oj: node; dj: node;
  private_store: bool; blast: bool; expand_store: bool; expand_ite: bool;
  sort_store: bool; index_before: bool;
}
let valid (n:node) = U.lt n.id 3758096384ul
let unary (n:node) (op:U.t) (parameters:U.t) =
  valid n && n.op = op && n.arity = 1ul && n.parameters = parameters
let array (n:node) = valid n && n.kind = 2ul && U.gt n.dims 0ul && U.lt n.dims 3758096384ul
let same_array (n m:node) =
  array n && array m && n.sort = m.sort && n.dims = m.dims &&
  n.domain = m.domain && n.domain_kind = m.domain_kind &&
  (n.dims = 1ul || (n.domain2 = m.domain2 && n.domain2_kind = m.domain2_kind)) &&
  n.range = m.range && n.range_kind = m.range_kind
let single (n:node) = array n && n.dims = 1ul && (n.domain_kind = 0ul || n.domain_kind = 1ul)
let index_kind (kind:U.t) = kind = 0ul || kind = 1ul || kind = 3ul
let indexed (n:node) =
  array n && (n.dims = 1ul || n.dims = 2ul) && index_kind n.domain_kind &&
  (n.dims = 1ul || index_kind n.domain2_kind)
let single_indexed (n:node) = indexed n && n.dims = 1ul
let same_domain (n m:node) =
  n.dims = m.dims && n.domain = m.domain && n.domain_kind = m.domain_kind &&
  (n.dims = 1ul || (n.domain2 = m.domain2 && n.domain2_kind = m.domain2_kind))
let same_index (n m:node) = valid n && valid m && n.sort = m.sort && n.id = m.id
let distinct_index (n m:node) =
  valid n && valid m && n.sort = m.sort &&
  ((n.op = 9ul && m.op = 9ul && n.number_valid && m.number_valid && n.number <> m.number) ||
   (n.op = 7ul && m.op = 8ul) || (n.op = 8ul && m.op = 7ul))
let same_point (a i j si sj:node) =
  same_index i si && (a.dims = 1ul || same_index j sj)
let distinct_point (a i j si sj:node) =
  distinct_index i si || (a.dims = 2ul && distinct_index j sj)
let select (p:request) =
  array p.a && valid p.source && p.source.op = 1ul && p.source.parameters = 0ul &&
  p.source.arg0 = p.a.id && p.source.sort = p.a.range &&
  p.source.arity = U.add p.a.dims 1ul
let scalar_select (p:request) =
  select p && indexed p.a && valid p.i && p.source.arg1 = p.i.id && p.i.sort = p.a.domain &&
  (p.a.dims = 1ul || (valid p.j && p.source.arg2 = p.j.id && p.j.sort = p.a.domain2))
let stored (p:request) =
  indexed p.a && p.a.op = 2ul && p.a.arity = U.add p.a.dims 2ul && p.a.parameters = 0ul &&
  same_array p.a p.base && valid p.si && valid p.sv &&
  p.a.arg0 = p.base.id && p.a.arg1 = p.si.id && p.a.last = p.sv.id &&
  (p.a.dims = 1ul && p.a.arg2 = p.sv.id ||
   p.a.dims = 2ul && valid p.sj && p.a.arg2 = p.sj.id && p.sj.sort = p.a.domain2) &&
  p.si.sort = p.a.domain && p.sv.sort = p.a.range
let constant (n value:node) =
  array n && unary n 3ul 1ul && valid value && n.arg0 = value.id && n.range = value.sort
let store (p:request) =
  same_array p.source p.a && p.source.op = 2ul && p.source.parameters = 0ul &&
  p.source.arg0 = p.a.id && valid p.v && p.source.last = p.v.id &&
  p.v.sort = p.source.range && p.source.arity = U.add p.source.dims 2ul
let scalar_store (p:request) =
  store p && indexed p.source && valid p.i && p.source.arg1 = p.i.id &&
  p.i.sort = p.source.domain &&
  (p.source.dims = 1ul && p.source.arg2 = p.v.id ||
   p.source.dims = 2ul && valid p.j && p.source.arg2 = p.j.id && p.j.sort = p.source.domain2)
let equality (p:request) =
  valid p.source && p.source.op = 6ul && p.source.kind = 0ul &&
  p.source.arity = 2ul && p.source.parameters = 0ul &&
  same_array p.a p.i && p.source.arg0 = p.a.id && p.source.arg1 = p.i.id
let boolean_map (n:node) (arity op:U.t) =
  indexed n && n.range_kind = 0ul && n.op = 4ul && n.parameters = 1ul &&
  n.arity = arity && n.function_arity = arity && n.function_op = op &&
  n.function_domain = n.range && n.function_range = n.range
let boolean_inputs (p:request) =
  indexed p.a && p.a.range_kind = 0ul && same_array p.a p.i &&
  valid p.source && p.source.arity = 2ul &&
  p.source.arg0 = p.a.id && p.source.arg1 = p.i.id
let deep_store (p:request) =
  indexed p.base && p.base.op = 2ul && p.base.arity = U.add p.base.dims 2ul && p.base.parameters = 0ul &&
  same_array p.base p.deep0 && valid p.deep1 && valid p.deep2 &&
  p.base.arg0 = p.deep0.id && p.base.arg1 = p.deep1.id && p.base.last = p.deep2.id &&
  (p.base.dims = 1ul && p.base.arg2 = p.deep2.id ||
   p.base.dims = 2ul && valid p.dj && p.base.arg2 = p.dj.id && p.dj.sort = p.base.domain2) &&
  p.deep1.sort = p.base.domain && p.deep2.sort = p.base.range
let applicable (p:request) (rule:U.t) =
  if rule = 1ul then scalar_select p && stored p && same_point p.a p.i p.j p.si p.sj
  else if rule = 2ul then scalar_select p && stored p && distinct_point p.a p.i p.j p.si p.sj
  else if rule = 3ul then scalar_select p && stored p &&
    not (same_point p.a p.i p.j p.si p.sj) && not (distinct_point p.a p.i p.j p.si p.sj) &&
    not p.private_store && (p.blast || (p.expand_store && p.base.op <> 2ul) || p.base.op = 3ul)
  else if rule = 4ul then select p && constant p.a p.base
  else if rule = 5ul then scalar_select p && p.expand_ite &&
    p.a.op = 5ul && p.a.arity = 3ul && p.a.parameters = 0ul &&
    valid p.base && p.base.kind = 0ul && same_array p.a p.si && same_array p.a p.sv &&
    p.a.arg0 = p.base.id && p.a.arg1 = p.si.id && p.a.arg2 = p.sv.id
  else if rule = 6ul then scalar_store p && stored p && same_point p.source p.i p.j p.si p.sj
  else if rule = 7ul then store p && constant p.a p.base && p.v.id = p.base.id
  else if rule = 8ul then scalar_store p && valid p.v &&
    p.v.op = 1ul && p.v.arity = U.add p.source.dims 1ul && p.v.parameters = 0ul &&
    p.v.arg0 = p.other0.id && p.v.arg1 = p.other1.id &&
    (p.source.dims = 1ul || p.v.arg2 = p.oj.id) &&
    same_array p.a p.other0 && p.a.id = p.other0.id && same_point p.source p.i p.j p.other1 p.oj
  else if rule = 9ul then indexed p.source && p.source.op = 4ul &&
    p.source.parameters = 1ul && (p.source.arity = 1ul || p.source.arity = 2ul) &&
    constant p.a p.base && indexed p.a &&
    p.source.arg0 = p.a.id && same_domain p.source p.a &&
    p.source.function_arity = p.source.arity && p.source.function_domain = p.a.range &&
    (p.source.arity = 1ul || (constant p.i p.other0 && indexed p.i &&
      p.source.arg1 = p.i.id && same_domain p.source p.i &&
      p.source.function_domain2 = p.i.range)) &&
    p.source.function_range = p.source.range
  else if rule = 10ul then equality p && constant p.a p.base && constant p.i p.other0
  else if rule = 11ul then equality p && indexed p.a && stored p && p.i.id = p.base.id
  else if rule = 12ul then same_array p.source p.a && p.source.range_kind = 0ul &&
    (unary p.source 10ul 1ul || unary p.source 11ul 0ul) && p.source.arg0 = p.a.id
  else if rule = 13ul then scalar_select p && p.a.op = 4ul && p.a.parameters = 1ul &&
    (p.a.arity = 1ul || p.a.arity = 2ul) && indexed p.base &&
    p.a.arg0 = p.base.id && same_domain p.a p.base &&
    p.a.function_arity = p.a.arity && p.a.function_domain = p.base.range &&
    (p.a.arity = 1ul || (indexed p.si && p.a.arg1 = p.si.id &&
      same_domain p.a p.si && p.a.function_domain2 = p.si.range)) &&
    p.a.function_range = p.a.range
  else if rule = 14ul then scalar_select p && p.a.op = 12ul && p.a.arity = 0ul &&
    p.a.parameters = 1ul && p.a.function_arity = p.a.dims &&
    p.a.function_domain = p.a.domain &&
    (p.a.dims = 1ul || p.a.function_domain2 = p.a.domain2) &&
    p.a.function_range = p.a.range
  else if rule = 15ul then scalar_store p && stored p && distinct_point p.source p.i p.j p.si p.sj &&
    p.sort_store && p.index_before
  else if rule = 16ul then scalar_store p && stored p && deep_store p && same_point p.source p.i p.j p.deep1 p.dj
  else if rule = 17ul then boolean_map p.source 1ul 1ul && boolean_map p.a 1ul 1ul &&
    same_array p.source p.a && same_array p.a p.base &&
    p.source.arg0 = p.a.id && p.a.arg0 = p.base.id
  else if rule = 18ul then boolean_inputs p && same_array p.source p.a &&
    boolean_map p.source 2ul 2ul && boolean_map p.i 2ul 2ul &&
    same_array p.i p.other0 && same_array p.i p.other1 &&
    p.i.arg0 = p.other0.id && p.i.arg1 = p.other1.id &&
    (p.a.id = p.other0.id || p.a.id = p.other1.id)
  else if rule = 19ul then boolean_inputs p && same_array p.source p.a &&
    boolean_map p.source 2ul 2ul && boolean_map p.i 1ul 1ul && p.i.arg0 = p.a.id
  else if rule = 20ul then boolean_inputs p && same_array p.source p.a &&
    boolean_map p.source 2ul 2ul && boolean_map p.i 1ul 1ul &&
    same_array p.i p.other0 && p.i.arg0 = p.other0.id &&
    boolean_map p.other0 2ul 2ul &&
    same_array p.other0 p.deep0 && same_array p.other0 p.deep1 &&
    p.other0.arg0 = p.deep0.id && p.other0.arg1 = p.deep1.id &&
    (p.a.id = p.deep0.id || p.a.id = p.deep1.id)
  else if rule = 21ul then boolean_inputs p && same_array p.source p.a &&
    p.source.op = 10ul && p.source.parameters = 1ul
  else if rule = 22ul then boolean_inputs p && same_array p.source p.a &&
    p.source.op = 13ul && p.source.parameters = 0ul
  else if rule = 23ul then boolean_inputs p && p.source.kind = 0ul &&
    p.source.sort = p.a.range && p.source.op = 14ul && p.source.parameters = 0ul
  else if rule = 24ul then boolean_inputs p && same_array p.source p.a &&
    boolean_map p.source 2ul 3ul && p.source.function_domain2 = p.source.range &&
    boolean_map p.i 2ul 3ul && p.i.function_domain2 = p.i.range &&
    same_array p.i p.other0 && same_array p.i p.other1 &&
    p.i.arg0 = p.other0.id && p.i.arg1 = p.other1.id &&
    (p.a.id = p.other0.id || p.a.id = p.other1.id)
  else if rule = 25ul then boolean_inputs p && same_array p.source p.a &&
    boolean_map p.source 2ul 3ul && p.source.function_domain2 = p.source.range &&
    boolean_map p.i 1ul 1ul && p.i.arg0 = p.a.id
  else if rule = 26ul then boolean_inputs p && same_array p.source p.a &&
    (boolean_map p.source 2ul 2ul || boolean_map p.source 2ul 3ul) &&
    p.source.function_domain2 = p.source.range && p.a.id = p.i.id
  else if rule = 27ul then boolean_inputs p && same_array p.source p.a &&
    boolean_map p.source 2ul 2ul && p.source.function_domain2 = p.source.range &&
    boolean_map p.a 1ul 1ul && same_array p.a p.base && p.a.arg0 = p.base.id &&
    boolean_map p.base 2ul 2ul && p.base.function_domain2 = p.base.range &&
    same_array p.base p.si && same_array p.base p.sv &&
    p.base.arg0 = p.si.id && p.base.arg1 = p.sv.id &&
    (p.i.id = p.si.id || p.i.id = p.sv.id)
  else if rule = 28ul then boolean_inputs p && same_array p.source p.a &&
    (boolean_map p.source 2ul 2ul || boolean_map p.source 2ul 3ul) &&
    p.source.function_domain2 = p.source.range &&
    boolean_map p.a 2ul p.source.function_op && p.a.function_domain2 = p.a.range &&
    same_array p.a p.base && same_array p.a p.si &&
    p.a.arg0 = p.base.id && p.a.arg1 = p.si.id &&
    (p.i.id = p.base.id || p.i.id = p.si.id)
  else false
let classify (p:request) : r:U.t{r = 0ul \/ applicable p r} =
  if applicable p 1ul then 1ul else if applicable p 2ul then 2ul
  else if applicable p 3ul then 3ul else if applicable p 4ul then 4ul
  else if applicable p 5ul then 5ul else if applicable p 6ul then 6ul
  else if applicable p 7ul then 7ul else if applicable p 8ul then 8ul
  else if applicable p 9ul then 9ul else if applicable p 10ul then 10ul
  else if applicable p 11ul then 11ul else if applicable p 12ul then 12ul
  else if applicable p 13ul then 13ul else if applicable p 14ul then 14ul
  else if applicable p 16ul then 16ul else if applicable p 15ul then 15ul
  else if applicable p 17ul then 17ul else if applicable p 18ul then 18ul
  else if applicable p 19ul then 19ul else if applicable p 20ul then 20ul
  else if applicable p 21ul then 21ul else if applicable p 22ul then 22ul
  else if applicable p 23ul then 23ul else if applicable p 24ul then 24ul
  else if applicable p 25ul then 25ul else if applicable p 26ul then 26ul
  else if applicable p 27ul then 27ul else if applicable p 28ul then 28ul else 0ul

type index (carrier:eqtype) =
  | Integer: int -> index carrier
  | Boolean: bool -> index carrier
  | Atom: carrier -> index carrier
  | Pair: index carrier -> index carrier -> index carrier
let point (#carrier:eqtype) (a:node) (ix:U.t -> GTot (index carrier)) (i j:node) : GTot (index carrier) =
  if a.dims = 2ul then Pair (ix i.id) (ix j.id) else ix i.id
let literal (#carrier:eqtype) (n:node) (ix:U.t -> GTot (index carrier)) : GTot prop =
  (n.op = 9ul /\ n.number_valid ==> ix n.id == Integer (I.v n.number)) /\
  (n.op = 7ul ==> ix n.id == Boolean true) /\
  (n.op = 8ul ==> ix n.id == Boolean false)
val lemma_distinct (#carrier:eqtype) (n m:node) (ix:U.t -> GTot (index carrier))
  : Lemma (requires distinct_index n m /\ literal n ix /\ literal m ix)
          (ensures ix n.id <> ix m.id)
val lemma_distinct_point (#carrier:eqtype) (a i j si sj:node) (ix:U.t -> GTot (index carrier))
  : Lemma (requires distinct_point a i j si sj /\ literal i ix /\ literal si ix /\
                    literal j ix /\ literal sj ix)
          (ensures point a ix i j <> point a ix si sj)
let faithful (#carrier:eqtype) (#b:Type0) (p:request) (av:U.t -> (index carrier) -> GTot b)
             (value:U.t -> GTot b) (ix:U.t -> GTot (index carrier)) (condition:U.t -> GTot bool)
  : GTot prop =
  literal p.i ix /\ literal p.si ix /\ literal p.j ix /\ literal p.sj ix /\
  (forall j. (p.a.op = 2ul ==> av p.a.id j ==
      (if j = point p.a ix p.si p.sj then value p.sv.id else av p.base.id j)) /\
    (p.a.op = 3ul ==> av p.a.id j == value p.base.id) /\
    (p.a.op = 5ul ==> av p.a.id j ==
      (if condition p.base.id then av p.si.id j else av p.sv.id j)) /\
    (p.i.op = 3ul ==> av p.i.id j == value p.other0.id)) /\
  (p.v.op = 1ul ==> value p.v.id == av p.other0.id (point p.other0 ix p.other1 p.oj))
let read_target (#carrier:eqtype) (#b:Type0) (p:request) (r:U.t) (av:U.t -> (index carrier) -> GTot b)
                (value:U.t -> GTot b) (ix:U.t -> GTot (index carrier)) (condition:U.t -> GTot bool) : GTot b =
  if r = 1ul then value p.sv.id
  else if r = 2ul then av p.base.id (point p.a ix p.i p.j)
  else if r = 3ul then
    if point p.a ix p.si p.sj = point p.a ix p.i p.j then value p.sv.id else av p.base.id (point p.a ix p.i p.j)
  else if r = 4ul then value p.base.id
  else if condition p.base.id then av p.si.id (point p.a ix p.i p.j) else av p.sv.id (point p.a ix p.i p.j)
val lemma_read (#carrier:eqtype) (#b:Type0) (p:request) (r:U.t) (av:U.t -> (index carrier) -> GTot b)
               (value:U.t -> GTot b) (ix:U.t -> GTot (index carrier)) (condition:U.t -> GTot bool)
  : Lemma (requires applicable p r /\ U.gte r 1ul /\ U.lte r 5ul /\ faithful p av value ix condition)
          (ensures av p.a.id (point p.a ix p.i p.j) == read_target p r av value ix condition)
let update (#carrier:eqtype) (#b:Type0) (a:(index carrier) -> GTot b) (i:(index carrier)) (v:b) (j:(index carrier)) : GTot b =
  if j = i then v else a j
let store_target (#carrier:eqtype) (#b:Type0) (p:request) (r:U.t) (av:U.t -> (index carrier) -> GTot b)
                 (value:U.t -> GTot b) (ix:U.t -> GTot (index carrier)) (j:(index carrier)) : GTot b =
  if r = 6ul then update (av p.base.id) (point p.source ix p.i p.j) (value p.v.id) j else av p.a.id j
val lemma_store (#carrier:eqtype) (#b:Type0) (p:request) (r:U.t) (av:U.t -> (index carrier) -> GTot b)
                (value:U.t -> GTot b) (ix:U.t -> GTot (index carrier)) (condition:U.t -> GTot bool) (j:(index carrier))
  : Lemma (requires applicable p r /\ U.gte r 6ul /\ U.lte r 8ul /\ faithful p av value ix condition)
          (ensures update (av p.a.id) (point p.source ix p.i p.j) (value p.v.id) j == store_target p r av value ix j)
val lemma_map (#carrier:eqtype) (#b:Type0) (#c:Type0) (p:request) (av:U.t -> (index carrier) -> GTot b)
              (value:U.t -> GTot b) (f:U.t -> b -> GTot c) (j:(index carrier))
  : Lemma (requires applicable p 9ul /\ p.source.arity = 1ul /\
                    (forall k. av p.a.id k == value p.base.id))
          (ensures f p.source.function_id (av p.a.id j) == f p.source.function_id (value p.base.id))
val lemma_binary_map (#carrier:eqtype) (#b #c #d:Type0) (p:request)
    (left:(index carrier) -> GTot b) (right:(index carrier) -> GTot c)
    (x:b) (y:c) (f:U.t -> b -> c -> GTot d) (j:(index carrier))
  : Lemma (requires applicable p 9ul /\ p.source.arity = 2ul /\
                    (forall k. left k == x /\ right k == y))
          (ensures f p.source.function_id (left j) (right j) == f p.source.function_id x y)
val lemma_equality (#carrier:eqtype) (#b:Type0) (p:request) (r:U.t) (av:U.t -> (index carrier) -> GTot b)
                   (value:U.t -> GTot b) (ix:U.t -> GTot (index carrier)) (condition:U.t -> GTot bool)
  : Lemma (requires applicable p r /\ (r = 10ul \/ r = 11ul) /\ faithful p av value ix condition)
          (ensures (forall j. av p.a.id j == av p.i.id j) <==>
            (if r = 10ul then value p.base.id == value p.other0.id
             else av p.base.id (point p.a ix p.si p.sj) == value p.sv.id))
val lemma_constant_read (#i:Type0) (#b:Type0) (point:i) (value:b)
  : Lemma ((fun (_:i) -> value) point == value)
val lemma_constant_equality (#i:Type0) (#b:Type0) (witness:i) (x y:b)
  : Lemma ((forall (_:i). x == y) <==> x == y)
val lemma_constant_store (#b:Type0) (same:b) (test:bool)
  : Lemma ((if test then same else same) == same)
let unary_set (op:U.t) (value:bool) : GTot bool =
  if op = 10ul then false || value else true && value
val lemma_unary_set (p:request) (value:bool)
  : Lemma (requires applicable p 12ul) (ensures unary_set p.source.op value = value)

val lemma_select_map (#carrier:eqtype) (#b #c:Type0) (p:request) (base:(index carrier) -> GTot b)
                     (mapped:(index carrier) -> GTot c) (f:b -> GTot c) (point:(index carrier))
  : Lemma (requires applicable p 13ul /\ p.a.arity = 1ul /\ (forall j. mapped j == f (base j)))
          (ensures mapped point == f (base point))
val lemma_select_binary_map (#carrier:eqtype) (#b #c #d:Type0) (p:request)
    (left:(index carrier) -> GTot b) (right:(index carrier) -> GTot c)
    (mapped:(index carrier) -> GTot d) (f:b -> c -> GTot d) (point:(index carrier))
  : Lemma (requires applicable p 13ul /\ p.a.arity = 2ul /\
                    (forall j. mapped j == f (left j) (right j)))
          (ensures mapped point == f (left point) (right point))
val lemma_select_as_array (#carrier:eqtype) (#b:Type0) (p:request) (array:(index carrier) -> GTot b)
                          (f:(index carrier) -> GTot b) (point:(index carrier))
  : Lemma (requires applicable p 14ul /\ (forall j. array j == f j))
          (ensures array point == f point)
val lemma_store_order (#carrier:eqtype) (#b:Type0) (p:request) (base:(index carrier) -> GTot b)
                      (ix:U.t -> GTot (index carrier)) (value:U.t -> GTot b) (j:(index carrier))
  : Lemma (requires applicable p 15ul /\ literal p.i ix /\ literal p.si ix /\
                    literal p.j ix /\ literal p.sj ix)
          (ensures update (update base (point p.source ix p.si p.sj) (value p.sv.id))
                          (point p.source ix p.i p.j) (value p.v.id) j ==
                   update (update base (point p.source ix p.i p.j) (value p.v.id))
                          (point p.source ix p.si p.sj) (value p.sv.id) j)
val lemma_nonconsecutive_store (#carrier:eqtype) (#b:Type0) (p:request) (base:(index carrier) -> GTot b)
                               (ix:U.t -> GTot (index carrier)) (value:U.t -> GTot b) (j:(index carrier))
  : Lemma (requires applicable p 16ul)
          (ensures update (update (update base (point p.source ix p.deep1 p.dj) (value p.deep2.id))
                                  (point p.source ix p.si p.sj) (value p.sv.id))
                          (point p.source ix p.i p.j) (value p.v.id) j ==
                   update (update base (point p.source ix p.si p.sj) (value p.sv.id))
                          (point p.source ix p.i p.j) (value p.v.id) j)

(* Primitive pointwise map/set meanings, never accepted rewrite equations. *)
let boolean_meaning (#carrier:eqtype) (n:node) (av:U.t -> (index carrier) -> GTot bool) : GTot prop =
  forall j.
    (n.op = 4ul /\ n.function_op = 1ul ==> av n.id j == not (av n.arg0 j)) /\
    (n.op = 4ul /\ n.function_op = 2ul ==> av n.id j == (av n.arg0 j && av n.arg1 j)) /\
    (n.op = 4ul /\ n.function_op = 3ul ==> av n.id j == (av n.arg0 j || av n.arg1 j)) /\
    (n.op = 10ul ==> av n.id j == (av n.arg0 j || av n.arg1 j)) /\
    (n.op = 13ul ==> av n.id j == (av n.arg0 j && not (av n.arg1 j)))
let boolean_target (#carrier:eqtype) (p:request) (r:U.t) (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier)) : GTot bool =
  if r = 17ul then av p.base.id j
  else if r = 18ul then av p.i.id j
  else if r = 19ul then false
  else if r = 20ul then av p.a.id j &&
    not (av (if p.a.id = p.deep0.id then p.deep1.id else p.deep0.id) j)
  else if r = 21ul then av p.a.id j || av p.i.id j
  else av p.a.id j && not (av p.i.id j)
val lemma_boolean (#carrier:eqtype) (p:request) (r:U.t) (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier))
  : Lemma (requires applicable p r /\ U.gte r 17ul /\ U.lte r 22ul /\
                    boolean_meaning p.source av /\ boolean_meaning p.a av /\
                    boolean_meaning p.i av /\ boolean_meaning p.other0 av)
          (ensures av p.source.id j == boolean_target p r av j)
val lemma_subset (#carrier:eqtype) (p:request) (av:U.t -> (index carrier) -> GTot bool)
  : Lemma (requires applicable p 23ul)
          (ensures (forall j. av p.a.id j ==> av p.i.id j) <==>
                   (forall j. (av p.a.id j && av p.i.id j) == av p.a.id j))
let boolean_or_target (#carrier:eqtype) (p:request) (r:U.t)
    (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier)) : GTot bool =
  if r = 24ul then av p.i.id j else true
val lemma_boolean_or (#carrier:eqtype) (p:request) (r:U.t)
    (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier))
  : Lemma (requires applicable p r /\ (r = 24ul \/ r = 25ul) /\
                    boolean_meaning p.source av /\ boolean_meaning p.i av)
          (ensures av p.source.id j == boolean_or_target p r av j)
val lemma_boolean_idempotence (#carrier:eqtype) (p:request)
    (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier))
  : Lemma (requires applicable p 26ul /\ boolean_meaning p.source av)
          (ensures av p.source.id j == av p.a.id j)
let commuted_complement_target (#carrier:eqtype) (p:request)
    (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier)) : GTot bool =
  av p.i.id j && not (av (if p.i.id = p.si.id then p.sv.id else p.si.id) j)
val lemma_commuted_complement (#carrier:eqtype) (p:request)
    (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier))
  : Lemma (requires applicable p 27ul /\ boolean_meaning p.source av /\
                    boolean_meaning p.a av /\ boolean_meaning p.base av)
          (ensures av p.source.id j == commuted_complement_target p av j)
val lemma_commuted_duplicate (#carrier:eqtype) (p:request)
    (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier))
  : Lemma (requires applicable p 28ul /\ boolean_meaning p.source av /\ boolean_meaning p.a av)
          (ensures av p.source.id j == av p.a.id j)
