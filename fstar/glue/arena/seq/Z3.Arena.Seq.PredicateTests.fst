module Z3.Arena.Seq.PredicateTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module P = Z3.Arena.Seq.Predicates
module T = Z3.Arena.Seq.RewriterTests
module I = FStar.Int32

let predicate (op:FStar.UInt32.t) : request =
  let p = T.seq_concat in
  { p with source = { p.source with op = op; sort_tag = 0ul; width = 0ul } }
let empty_left (p:request) = { p with left = { p.left with op = 88ul } }
let empty_right (p:request) = { p with right = { p.right with op = 88ul } }
let member (op:FStar.UInt32.t) : request =
  let p = predicate 104ul in
  { p with right = { p.right with op = op; sort_tag = 6ul; width = 20ul; high = 10ul } }

let lemma_predicates () : Lemma True =
  assert_norm ((P.reduce (empty_right (predicate 106ul))).number = I.one);
  assert_norm ((P.reduce (T.self (predicate 106ul))).number = I.one);
  assert_norm ((P.reduce (empty_left (predicate 106ul))).kind = 310ul);
  assert_norm ((P.reduce (empty_left (predicate 107ul))).number = I.one);
  assert_norm ((P.reduce (T.self (predicate 107ul))).number = I.one);
  assert_norm ((P.reduce (empty_right (predicate 107ul))).kind = 310ul);
  assert_norm ((P.reduce (empty_left (predicate 108ul))).number = I.one);
  assert_norm ((P.reduce (T.self (predicate 108ul))).number = I.one);
  assert_norm ((P.reduce (empty_right (predicate 108ul))).kind = 310ul)

let lemma_membership () : Lemma True =
  assert_norm ((P.reduce (member 92ul)).kind = 4ul /\ (P.reduce (member 92ul)).number = I.zero);
  assert_norm ((P.reduce (member 93ul)).number = I.one);
  let p = member 105ul in
  let single = { p with right = { p.right with arity = 1ul; arg0 = 4ul };
                       right0 = { p.left with id = 4ul } } in
  assert_norm ((P.reduce single).kind = 310ul /\ (P.reduce single).second = 4ul);
  assert_norm (not (P.checked single { (P.reduce single) with second = 2ul }));
  assert_norm ((P.reduce { single with right = { single.right with high = 11ul } }).kind = 0ul);
  assert_norm ((P.reduce { single with right0 = { single.right0 with width = 11ul } }).kind = 0ul);
  assert_norm ((P.reduce { single with right0 = { single.right0 with id = 5ul } }).kind = 0ul)

let lemma_contains_extraction () : Lemma True =
  let base = predicate 106ul in
  let p = { base with right = { base.right with op = 100ul; arity = 3ul;
      arg0 = base.left.id; arg1 = 7ul; arg2 = 8ul } } in
  assert_norm ((P.reduce p).kind = 4ul /\ (P.reduce p).number = I.one);
  assert_norm (not (P.checked p { (P.reduce p) with number = I.zero }));
  assert_norm ((P.reduce { p with right = { p.right with arg0 = 9ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with right = { p.right with parameters = 1ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with right = { p.right with arity = 2ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with right = { p.right with width = 11ul } }).kind = 0ul)

let lemma_contains_front_pair () : Lemma True =
  let base = predicate 106ul in
  let p = { base with left = { base.left with op = 90ul; arity = 2ul; arg0 = 7ul; arg1 = 8ul };
      atom = { base.left with id = 8ul; op = 90ul; arity = 2ul; arg0 = 9ul; arg1 = 10ul };
      right = { base.right with op = 90ul; arity = 2ul; arg0 = 7ul; arg1 = 9ul } } in
  assert_norm ((P.reduce p).kind = 4ul /\ (P.reduce p).number = I.one);
  assert_norm (not (P.checked p { (P.reduce p) with number = I.zero }));
  assert_norm ((P.reduce { p with atom = { p.atom with id = 11ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with atom = { p.atom with arg0 = 11ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with atom = { p.atom with parameters = 1ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with atom = { p.atom with arity = 3ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with atom = { p.atom with width = 11ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with right = { p.right with arg0 = 11ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with left = { p.left with arity = 3ul } }).kind = 0ul)

let lemma_controls () : Lemma True =
  let p = empty_left (predicate 106ul) in
  assert_norm (not (P.checked p { (P.reduce p) with operand = 1ul }));
  assert_norm ((P.reduce { p with right = { p.right with width = 11ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with source = { p.source with arg1 = 8ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with source = { p.source with parameters = 1ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with source = { p.source with sort_tag = 1ul } }).kind = 0ul);
  assert_norm ((P.reduce (predicate 106ul)).kind = 0ul);
  assert_norm ((P.reduce (predicate 107ul)).kind = 0ul);
  assert_norm ((P.reduce (predicate 108ul)).kind = 0ul)

let lemma_self_replacement () : Lemma True =
  let base = predicate 107ul in
  let p = { base with left = { base.left with op = 132ul; arity = 3ul;
      arg0 = 7ul; arg1 = base.right.id; arg2 = 7ul };
      factor = { base.left with id = 7ul } } in
  let r = P.reduce p in
  assert_norm (r.kind = 315ul /\ r.opcode = 107ul /\ r.operand = 7ul /\
               r.second = p.right.id);
  let suffix = { p with source = { p.source with op = 108ul } } in
  assert_norm ((P.reduce suffix).kind = 315ul /\ (P.reduce suffix).opcode = 108ul);
  assert_norm (not (P.checked p { r with opcode = 108ul }));
  assert_norm (not (P.checked p { r with operand = p.left.id }));
  assert_norm ((P.reduce { p with left = { p.left with arg2 = 9ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with left = { p.left with arg1 = 9ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with left = { p.left with parameters = 1ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with left = { p.left with arity = 2ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with factor = { p.factor with id = 9ul } }).kind = 0ul);
  assert_norm ((P.reduce { p with factor = { p.factor with width = 11ul } }).kind = 0ul)
