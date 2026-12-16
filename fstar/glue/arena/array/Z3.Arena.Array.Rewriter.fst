module Z3.Arena.Array.Rewriter

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module U = FStar.UInt32

let lemma_distinct (#carrier:eqtype) (n m:node) (ix:U.t -> GTot (index carrier))
  : Lemma (requires distinct_index n m /\ literal n ix /\ literal m ix)
          (ensures ix n.id <> ix m.id) = ()
let lemma_distinct_point (#carrier:eqtype) (a i j si sj:node) (ix:U.t -> GTot (index carrier)) =
  if distinct_index i si then lemma_distinct i si ix
  else lemma_distinct j sj ix
let lemma_read (#carrier:eqtype) (#b:Type0) (p:request) (r:U.t) (av:U.t -> (index carrier) -> GTot b)
               (value:U.t -> GTot b) (ix:U.t -> GTot (index carrier)) (condition:U.t -> GTot bool)
  : Lemma (requires applicable p r /\ U.gte r 1ul /\ U.lte r 5ul /\ faithful p av value ix condition)
          (ensures av p.a.id (point p.a ix p.i p.j) == read_target p r av value ix condition) =
  if r = 1ul then ()
  else if r = 2ul then lemma_distinct_point p.a p.i p.j p.si p.sj ix
  else if r = 3ul then ()
  else if r = 4ul then ()
  else ()
let lemma_store (#carrier:eqtype) (#b:Type0) (p:request) (r:U.t) (av:U.t -> (index carrier) -> GTot b)
                (value:U.t -> GTot b) (ix:U.t -> GTot (index carrier)) (condition:U.t -> GTot bool) (j:(index carrier))
  : Lemma (requires applicable p r /\ U.gte r 6ul /\ U.lte r 8ul /\ faithful p av value ix condition)
          (ensures update (av p.a.id) (point p.source ix p.i p.j) (value p.v.id) j == store_target p r av value ix j) =
  if r = 6ul then
    (if j = point p.source ix p.i p.j then () else ())
  else if r = 7ul then ()
  else ()
let lemma_map (#carrier:eqtype) (#b:Type0) (#c:Type0) (p:request) (av:U.t -> (index carrier) -> GTot b)
              (value:U.t -> GTot b) (f:U.t -> b -> GTot c) (j:(index carrier))
  : Lemma (requires applicable p 9ul /\ p.source.arity = 1ul /\
                    (forall k. av p.a.id k == value p.base.id))
          (ensures f p.source.function_id (av p.a.id j) == f p.source.function_id (value p.base.id)) = ()
let lemma_binary_map (#carrier:eqtype) #b #c #d p left right x y f j = ()
let lemma_equal_constants (#carrier:eqtype) (#b:Type0) (left right:(index carrier) -> GTot b) (x y:b)
  : Lemma (requires (forall j. left j == x /\ right j == y))
          (ensures (forall j. left j == right j) <==> x == y) =
  assert (left (Boolean false) == x /\ right (Boolean false) == y)
let lemma_equal_store (#carrier:eqtype) (#b:Type0) (left base:(index carrier) -> GTot b) (point:(index carrier)) (value:b)
  : Lemma (requires (forall j. left j == update base point value j))
          (ensures (forall j. left j == base j) <==> base point == value) =
  assert (left point == value)
let lemma_equality (#carrier:eqtype) (#b:Type0) (p:request) (r:U.t) (av:U.t -> (index carrier) -> GTot b)
                   (value:U.t -> GTot b) (ix:U.t -> GTot (index carrier)) (condition:U.t -> GTot bool)
  : Lemma (requires applicable p r /\ (r = 10ul \/ r = 11ul) /\ faithful p av value ix condition)
          (ensures (forall j. av p.a.id j == av p.i.id j) <==>
            (if r = 10ul then value p.base.id == value p.other0.id
             else av p.base.id (point p.a ix p.si p.sj) == value p.sv.id)) =
  if r = 10ul then
    lemma_equal_constants (av p.a.id) (av p.i.id) (value p.base.id) (value p.other0.id)
  else lemma_equal_store (av p.a.id) (av p.base.id) (point p.a ix p.si p.sj) (value p.sv.id)
let lemma_constant_read (#i:Type0) (#b:Type0) (point:i) (value:b)
  : Lemma ((fun (_:i) -> value) point == value) = ()
let lemma_constant_equality (#i:Type0) (#b:Type0) (witness:i) (x y:b)
  : Lemma ((forall (_:i). x == y) <==> x == y) = ()
let lemma_constant_store (#b:Type0) (same:b) (test:bool)
  : Lemma ((if test then same else same) == same) = ()
let lemma_unary_set (p:request) (value:bool)
  : Lemma (requires applicable p 12ul) (ensures unary_set p.source.op value = value) = ()

let lemma_select_map (#carrier:eqtype) #b #c p base mapped f point = ()
let lemma_select_binary_map (#carrier:eqtype) #b #c #d p left right mapped f point = ()
let lemma_select_as_array (#carrier:eqtype) #b p array f point = ()
let lemma_store_order (#carrier:eqtype) #b p base ix value j =
  lemma_distinct_point p.source p.i p.j p.si p.sj ix;
  if j = point p.source ix p.i p.j then () else if j = point p.source ix p.si p.sj then () else ()
let lemma_nonconsecutive_store (#carrier:eqtype) #b p base ix value j =
  if j = point p.source ix p.i p.j then () else if j = point p.source ix p.si p.sj then () else ()
let lemma_point_not (#carrier:eqtype) (n:node) (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier))
  : Lemma (requires boolean_meaning n av /\ n.op = 4ul /\ n.function_op = 1ul)
          (ensures av n.id j == not (av n.arg0 j)) = ()
let lemma_point_and (#carrier:eqtype) (n:node) (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier))
  : Lemma (requires boolean_meaning n av /\ n.op = 4ul /\ n.function_op = 2ul)
          (ensures av n.id j == (av n.arg0 j && av n.arg1 j)) = ()
let boolean_shape (p:request) (r:U.t) =
  p.source.arg0 = p.a.id &&
  (if r = 17ul then
     p.source.op = 4ul && p.source.function_op = 1ul &&
     p.a.op = 4ul && p.a.function_op = 1ul && p.a.arg0 = p.base.id
   else p.source.arg1 = p.i.id &&
     (if r = 21ul then p.source.op = 10ul
      else if r = 22ul then p.source.op = 13ul
      else p.source.op = 4ul && p.source.function_op = 2ul &&
        (if r = 18ul then
           p.i.op = 4ul && p.i.function_op = 2ul &&
           p.i.arg0 = p.other0.id && p.i.arg1 = p.other1.id &&
           (p.a.id = p.other0.id || p.a.id = p.other1.id)
         else p.i.op = 4ul && p.i.function_op = 1ul &&
           (if r = 19ul then p.i.arg0 = p.a.id
            else p.i.arg0 = p.other0.id &&
              p.other0.op = 4ul && p.other0.function_op = 2ul &&
              p.other0.arg0 = p.deep0.id && p.other0.arg1 = p.deep1.id &&
              (p.a.id = p.deep0.id || p.a.id = p.deep1.id)))))
let lemma_boolean_shape (p:request) (r:U.t)
  : Lemma (requires applicable p r /\ U.gte r 17ul /\ U.lte r 22ul)
          (ensures boolean_shape p r) =
  if r = 17ul then () else if r = 18ul then () else if r = 19ul then ()
  else if r = 20ul then () else if r = 21ul then () else ()
let lemma_boolean_points (#carrier:eqtype) (p:request) (r:U.t) (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier))
  : Lemma (requires boolean_shape p r /\ U.gte r 17ul /\ U.lte r 22ul /\
                    boolean_meaning p.source av /\ boolean_meaning p.a av /\
                    boolean_meaning p.i av /\ boolean_meaning p.other0 av)
          (ensures av p.source.id j == boolean_target p r av j) =
  if r = 17ul then (
    lemma_point_not p.source av j;
    lemma_point_not p.a av j)
  else if r = 18ul then (
    lemma_point_and p.source av j;
    lemma_point_and p.i av j)
  else if r = 19ul then (
    lemma_point_and p.source av j;
    lemma_point_not p.i av j)
  else if r = 20ul then (
    lemma_point_and p.source av j;
    lemma_point_not p.i av j;
    lemma_point_and p.other0 av j;
    if p.a.id = p.deep0.id then () else ())
  else ()
#push-options "--fuel 0 --ifuel 0"
let lemma_boolean (#carrier:eqtype) p r av j =
  lemma_boolean_shape p r;
  lemma_boolean_points p r av j
#pop-options
let lemma_subset (#carrier:eqtype) p av =
  let point (j:(index carrier)) : Lemma ((av p.a.id j ==> av p.i.id j) <==>
                              (av p.a.id j && av p.i.id j) == av p.a.id j) = () in
  FStar.Classical.forall_intro point

let lemma_point_or (#carrier:eqtype) (n:node)
    (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier))
  : Lemma (requires boolean_meaning n av /\ n.op = 4ul /\ n.function_op = 3ul)
          (ensures av n.id j == (av n.arg0 j || av n.arg1 j)) = ()
let boolean_or_shape (p:request) (r:U.t) =
  p.source.op = 4ul && p.source.function_op = 3ul &&
  p.source.arg0 = p.a.id && p.source.arg1 = p.i.id && p.i.op = 4ul &&
  (if r = 24ul then p.i.function_op = 3ul &&
     p.i.arg0 = p.other0.id && p.i.arg1 = p.other1.id &&
     (p.a.id = p.other0.id || p.a.id = p.other1.id)
   else p.i.function_op = 1ul && p.i.arg0 = p.a.id)
let lemma_boolean_or_shape (p:request) (r:U.t)
  : Lemma (requires applicable p r /\ (r = 24ul \/ r = 25ul))
          (ensures boolean_or_shape p r) =
  if r = 24ul then () else ()
let lemma_boolean_or_points (#carrier:eqtype) (p:request) (r:U.t)
    (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier))
  : Lemma (requires boolean_or_shape p r /\ (r = 24ul \/ r = 25ul) /\
                    boolean_meaning p.source av /\ boolean_meaning p.i av)
          (ensures av p.source.id j == boolean_or_target p r av j) =
  lemma_point_or p.source av j;
  if r = 24ul then lemma_point_or p.i av j else lemma_point_not p.i av j
#push-options "--fuel 0 --ifuel 0"
let lemma_boolean_or (#carrier:eqtype) p r av j =
  lemma_boolean_or_shape p r;
  lemma_boolean_or_points p r av j
#pop-options

let lemma_idempotence_shape (p:request)
  : Lemma (requires applicable p 26ul)
    (ensures p.source.op = 4ul /\
      (p.source.function_op = 2ul \/ p.source.function_op = 3ul) /\
      p.source.arg0 = p.a.id /\ p.source.arg1 = p.a.id) =
  assert_norm (applicable p 26ul ==
    (boolean_inputs p && same_array p.source p.a &&
      (boolean_map p.source 2ul 2ul || boolean_map p.source 2ul 3ul) &&
      p.source.function_domain2 = p.source.range && p.a.id = p.i.id))
let lemma_idempotence_point (#carrier:eqtype) (n:node)
    (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier))
  : Lemma (requires boolean_meaning n av /\ n.op = 4ul /\
      (n.function_op = 2ul \/ n.function_op = 3ul) /\ n.arg0 = n.arg1)
    (ensures av n.id j == av n.arg0 j) =
  if n.function_op = 2ul then lemma_point_and n av j else lemma_point_or n av j
#push-options "--fuel 0 --ifuel 0"
let lemma_boolean_idempotence (#carrier:eqtype) p av j =
  lemma_idempotence_shape p;
  lemma_idempotence_point p.source av j
#pop-options

let commuted_complement_shape (p:request) =
  p.source.op = 4ul && p.source.function_op = 2ul &&
  p.source.arg0 = p.a.id && p.source.arg1 = p.i.id &&
  p.a.op = 4ul && p.a.function_op = 1ul && p.a.arg0 = p.base.id &&
  p.base.op = 4ul && p.base.function_op = 2ul &&
  p.base.arg0 = p.si.id && p.base.arg1 = p.sv.id &&
  (p.i.id = p.si.id || p.i.id = p.sv.id)
let lemma_commuted_complement_shape (p:request)
  : Lemma (requires applicable p 27ul) (ensures commuted_complement_shape p) =
  assert_norm (applicable p 27ul ==
    (boolean_inputs p && same_array p.source p.a &&
      boolean_map p.source 2ul 2ul && p.source.function_domain2 = p.source.range &&
      boolean_map p.a 1ul 1ul && same_array p.a p.base && p.a.arg0 = p.base.id &&
      boolean_map p.base 2ul 2ul && p.base.function_domain2 = p.base.range &&
      same_array p.base p.si && same_array p.base p.sv &&
      p.base.arg0 = p.si.id && p.base.arg1 = p.sv.id &&
      (p.i.id = p.si.id || p.i.id = p.sv.id)))
let lemma_commuted_complement_points (#carrier:eqtype) (p:request)
    (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier))
  : Lemma (requires commuted_complement_shape p /\ boolean_meaning p.source av /\
                    boolean_meaning p.a av /\ boolean_meaning p.base av)
          (ensures av p.source.id j == commuted_complement_target p av j) =
  lemma_point_and p.source av j;
  lemma_point_not p.a av j;
  lemma_point_and p.base av j;
  if p.i.id = p.si.id then () else ()
#push-options "--fuel 0 --ifuel 0"
let lemma_commuted_complement (#carrier:eqtype) p av j =
  lemma_commuted_complement_shape p;
  lemma_commuted_complement_points p av j
#pop-options

let commuted_duplicate_shape (p:request) =
  p.source.op = 4ul && p.a.op = 4ul &&
  (p.source.function_op = 2ul || p.source.function_op = 3ul) &&
  p.a.function_op = p.source.function_op &&
  p.source.arg0 = p.a.id && p.source.arg1 = p.i.id &&
  p.a.arg0 = p.base.id && p.a.arg1 = p.si.id &&
  (p.i.id = p.base.id || p.i.id = p.si.id)
let lemma_commuted_duplicate_shape (p:request)
  : Lemma (requires applicable p 28ul) (ensures commuted_duplicate_shape p) =
  assert_norm (applicable p 28ul ==
    (boolean_inputs p && same_array p.source p.a &&
      (boolean_map p.source 2ul 2ul || boolean_map p.source 2ul 3ul) &&
      p.source.function_domain2 = p.source.range &&
      boolean_map p.a 2ul p.source.function_op && p.a.function_domain2 = p.a.range &&
      same_array p.a p.base && same_array p.a p.si &&
      p.a.arg0 = p.base.id && p.a.arg1 = p.si.id &&
      (p.i.id = p.base.id || p.i.id = p.si.id)))
let lemma_commuted_duplicate_points (#carrier:eqtype) (p:request)
    (av:U.t -> (index carrier) -> GTot bool) (j:(index carrier))
  : Lemma (requires commuted_duplicate_shape p /\
      boolean_meaning p.source av /\ boolean_meaning p.a av)
    (ensures av p.source.id j == av p.a.id j) =
  if p.source.function_op = 2ul then (
    lemma_point_and p.source av j;
    lemma_point_and p.a av j)
  else (
    lemma_point_or p.source av j;
    lemma_point_or p.a av j)
#push-options "--fuel 0 --ifuel 0"
let lemma_commuted_duplicate (#carrier:eqtype) p av j =
  lemma_commuted_duplicate_shape p;
  lemma_commuted_duplicate_points p av j
#pop-options

let rec away (#carrier:eqtype) (#b:Type0) (stores:list ((index carrier) & b)) (point:(index carrier)) : GTot prop =
  match stores with
  | [] -> True
  | (i,_)::tail -> i <> point /\ away tail point
let rec skip_chain (#carrier:eqtype) (#b:Type0) (base:(index carrier) -> GTot b) (stores:list ((index carrier) & b)) (point:(index carrier))
  : GTot b =
  match stores with
  | [] -> base point
  | (i,v)::tail -> if point = i then v else skip_chain base tail point
let rec lemma_skip_chain (#carrier:eqtype) (#b:Type0) (base:(index carrier) -> GTot b) (stores:list ((index carrier) & b)) (point:(index carrier))
  : Lemma (requires away stores point)
          (ensures skip_chain base stores point == base point) =
  match stores with
  | [] -> ()
  | (i,v)::tail -> lemma_skip_chain base tail point
