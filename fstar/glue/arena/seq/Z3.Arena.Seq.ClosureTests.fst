module Z3.Arena.Seq.ClosureTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module C = Z3.Arena.Seq.Closures
module T = Z3.Arena.Seq.RewriterTests

let epsilon_left (p:request) =
  { p with left = { p.left with op = 105ul; arity = 1ul; arg0 = 4ul; high = 10ul };
           factor = { p.factor with op = 88ul; sort_tag = 5ul; width = 10ul } }
let epsilon_right (p:request) =
  { p with right = { p.right with op = 105ul; arity = 1ul; arg0 = 6ul; high = 10ul };
           right0 = { p.factor with id = 6ul; op = 88ul; sort_tag = 5ul; width = 10ul } }
let star_left (p:request) =
  { p with left = { p.left with op = 109ul; arity = 1ul; arg0 = 4ul } }

let lemma_concat () : Lemma True =
  assert_norm ((C.reduce (T.none_left (T.binary 98ul))).kind = 304ul);
  assert_norm ((C.reduce (T.none_right (T.binary 98ul))).kind = 304ul);
  assert_norm ((C.reduce (epsilon_left (T.binary 98ul))).result = 2ul);
  assert_norm ((C.reduce (epsilon_right (T.binary 98ul))).result = 1ul);
  assert_norm ((C.reduce (T.binary 98ul)).kind = 0ul)

let lemma_closures () : Lemma True =
  assert_norm ((C.reduce (star_left (T.unary 109ul))).result = 1ul);
  assert_norm ((C.reduce (T.all_left (T.unary 109ul))).result = 1ul);
  assert_norm ((C.reduce (T.none_left (T.unary 109ul))).kind = 311ul);
  assert_norm ((C.reduce (epsilon_left (T.unary 109ul))).result = 1ul);
  assert_norm ((C.reduce (T.none_left (T.unary 110ul))).result = 1ul);
  assert_norm ((C.reduce (epsilon_left (T.unary 110ul))).result = 1ul);
  assert_norm ((C.reduce (star_left (T.unary 110ul))).result = 1ul);
  assert_norm ((C.reduce (T.all_left (T.unary 110ul))).result = 1ul);
  assert_norm ((C.reduce (T.none_left (T.unary 111ul))).kind = 311ul);
  assert_norm ((C.reduce (epsilon_left (T.unary 111ul))).result = 1ul);
  assert_norm ((C.reduce (star_left (T.unary 111ul))).result = 1ul);
  assert_norm ((C.reduce (T.all_left (T.unary 111ul))).result = 1ul)

let lemma_controls () : Lemma True =
  let p = epsilon_left (T.binary 98ul) in
  assert_norm (not (C.checked p { (C.reduce p) with result = 1ul }));
  assert_norm ((C.reduce { p with factor = { p.factor with width = 11ul } }).kind = 0ul);
  assert_norm ((C.reduce { p with left = { p.left with arg0 = 5ul } }).kind = 0ul);
  assert_norm ((C.reduce { p with right = { p.right with width = 21ul } }).kind = 0ul);
  assert_norm ((C.reduce { p with source = { p.source with arity = 3ul } }).kind = 0ul);
  let s = star_left (T.unary 109ul) in
  assert_norm ((C.reduce { s with factor = { s.factor with width = 21ul } }).kind = 0ul);
  assert_norm ((C.reduce { s with left = { s.left with parameters = 1ul } }).kind = 0ul);
  assert_norm (not (C.checked s { (C.reduce s) with kind = 311ul }));
  assert_norm ((C.reduce (T.unary 109ul)).kind = 0ul);
  assert_norm ((C.reduce (T.unary 110ul)).kind = 0ul);
  assert_norm ((C.reduce (T.unary 111ul)).kind = 0ul)
