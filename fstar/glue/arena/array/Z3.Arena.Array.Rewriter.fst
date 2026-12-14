module Z3.Arena.Array.Rewriter

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module U = FStar.UInt32

let lemma_distinct (n m:node) (ix:U.t -> GTot index)
  : Lemma (requires distinct_index n m /\ literal n ix /\ literal m ix)
          (ensures ix n.id <> ix m.id) = ()
let lemma_read (#b:Type0) (p:request) (r:U.t) (av:U.t -> index -> GTot b)
               (value:U.t -> GTot b) (ix:U.t -> GTot index) (condition:U.t -> GTot bool)
  : Lemma (requires applicable p r /\ U.gte r 1ul /\ U.lte r 5ul /\ faithful p av value ix condition)
          (ensures av p.a.id (ix p.i.id) == read_target p r av value ix condition) =
  if r = 2ul then lemma_distinct p.i p.si ix else ()
let lemma_store (#b:Type0) (p:request) (r:U.t) (av:U.t -> index -> GTot b)
                (value:U.t -> GTot b) (ix:U.t -> GTot index) (condition:U.t -> GTot bool) (j:index)
  : Lemma (requires applicable p r /\ U.gte r 6ul /\ U.lte r 8ul /\ faithful p av value ix condition)
          (ensures update (av p.a.id) (ix p.i.id) (value p.v.id) j == store_target p r av value ix j) =
  if j = ix p.i.id then () else ()
let lemma_map (#b:Type0) (#c:Type0) (p:request) (av:U.t -> index -> GTot b)
              (value:U.t -> GTot b) (f:U.t -> b -> GTot c) (j:index)
  : Lemma (requires applicable p 9ul /\ (forall k. av p.a.id k == value p.base.id))
          (ensures f p.source.function_id (av p.a.id j) == f p.source.function_id (value p.base.id)) = ()
let lemma_equal_constants (#b:Type0) (left right:index -> GTot b) (x y:b)
  : Lemma (requires (forall j. left j == x /\ right j == y))
          (ensures (forall j. left j == right j) <==> x == y) =
  assert (left (Boolean false) == x /\ right (Boolean false) == y)
let lemma_equal_store (#b:Type0) (left base:index -> GTot b) (point:index) (value:b)
  : Lemma (requires (forall j. left j == update base point value j))
          (ensures (forall j. left j == base j) <==> base point == value) =
  assert (left point == value)
let lemma_equality (#b:Type0) (p:request) (r:U.t) (av:U.t -> index -> GTot b)
                   (value:U.t -> GTot b) (ix:U.t -> GTot index) (condition:U.t -> GTot bool)
  : Lemma (requires applicable p r /\ (r = 10ul \/ r = 11ul) /\ faithful p av value ix condition)
          (ensures (forall j. av p.a.id j == av p.i.id j) <==>
            (if r = 10ul then value p.base.id == value p.other0.id
             else av p.base.id (ix p.si.id) == value p.sv.id)) =
  if r = 10ul then
    lemma_equal_constants (av p.a.id) (av p.i.id) (value p.base.id) (value p.other0.id)
  else lemma_equal_store (av p.a.id) (av p.base.id) (ix p.si.id) (value p.sv.id)
let lemma_constant_read (#i:Type0) (#b:Type0) (point:i) (value:b)
  : Lemma ((fun (_:i) -> value) point == value) = ()
let lemma_constant_equality (#i:Type0) (#b:Type0) (witness:i) (x y:b)
  : Lemma ((forall (_:i). x == y) <==> x == y) = ()
let lemma_constant_store (#b:Type0) (same:b) (test:bool)
  : Lemma ((if test then same else same) == same) = ()
let lemma_unary_set (p:request) (value:bool)
  : Lemma (requires applicable p 12ul) (ensures unary_set p.source.op value = value) = ()

let rec away (#b:Type0) (stores:list (index & b)) (point:index) : GTot prop =
  match stores with
  | [] -> True
  | (i,_)::tail -> i <> point /\ away tail point
let rec skip_chain (#b:Type0) (base:index -> GTot b) (stores:list (index & b)) (point:index)
  : GTot b =
  match stores with
  | [] -> base point
  | (i,v)::tail -> if point = i then v else skip_chain base tail point
let rec lemma_skip_chain (#b:Type0) (base:index -> GTot b) (stores:list (index & b)) (point:index)
  : Lemma (requires away stores point)
          (ensures skip_chain base stores point == base point) =
  match stores with
  | [] -> ()
  | (i,v)::tail -> lemma_skip_chain base tail point
