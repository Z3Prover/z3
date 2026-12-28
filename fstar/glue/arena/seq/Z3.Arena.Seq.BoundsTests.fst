module Z3.Arena.Seq.BoundsTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module B = Z3.Arena.Seq.Bounds
module T = Z3.Arena.Seq.RewriterTests
module I = FStar.Int32

let slice : request =
  let p = T.seq_concat in
  { p with source = { p.source with op = 100ul; arity = 3ul; arg2 = 5ul };
           right = { p.right with op = 5ul; sort_tag = 1ul; width = 0ul;
                                  parameters = 2ul; number_valid = true };
           third = { p.third with id = 5ul; op = 6ul; sort_tag = 1ul; width = 0ul;
                                  parameters = 2ul; number_valid = true; number = I.one } }
let unit_slice = { slice with left = { slice.left with op = 89ul; arity = 1ul; arg0 = 4ul };
                             factor = { slice.factor with sort_tag = 4ul } }
let at = { unit_slice with source = { unit_slice.source with op = 101ul; arity = 2ul } }

let lemma_boundaries () : Lemma True =
  assert_norm ((B.reduce { slice with left = { slice.left with op = 88ul } }).kind = 309ul);
  assert_norm ((B.reduce { slice with right = { slice.right with op = 6ul; number = I.int_to_t (-1) } }).kind = 309ul);
  assert_norm ((B.reduce { slice with third = { slice.third with op = 5ul; number = I.zero } }).kind = 309ul);
  let full = { slice with third = { slice.third with op = 91ul; arity = 1ul;
                                    parameters = 0ul; arg0 = 1ul } } in
  assert_norm ((B.reduce full).result = 1ul);
  let empty_other_length = { full with left = { full.left with op = 88ul };
                                      third = { full.third with arg0 = 8ul } } in
  assert_norm ((B.reduce empty_other_length).kind = 309ul);
  assert_norm ((B.reduce unit_slice).result = 1ul);
  assert_norm ((B.reduce { unit_slice with right = { slice.third with id = 2ul } }).kind = 309ul);
  assert_norm ((B.reduce { at with left = { at.left with op = 88ul; arity = 0ul } }).kind = 309ul);
  assert_norm ((B.reduce { at with right = { at.right with op = 6ul; number = I.int_to_t (-1) } }).kind = 309ul);
  assert_norm ((B.reduce at).result = 1ul);
  assert_norm ((B.reduce { at with right = { slice.third with id = 2ul } }).kind = 309ul);
  let nth = { at with source = { at.source with op = 102ul; sort_tag = 4ul; width = 20ul } } in
  assert_norm ((B.reduce nth).result = 4ul);
  assert_norm ((B.reduce { nth with source = { nth.source with op = 103ul } }).result = 4ul);
  assert_norm (not (B.checked full { (B.reduce full) with result = 2ul }));
  assert_norm (not (B.checked at { (B.reduce at) with kind = 309ul }));
  assert_norm ((B.reduce { full with third = { full.third with arg0 = 2ul } }).kind = 0ul);
  assert_norm ((B.reduce { nth with factor = { nth.factor with width = 21ul } }).kind = 0ul);
  assert_norm ((B.reduce { nth with right = { nth.right with number_valid = false } }).kind = 0ul);
  assert_norm ((B.reduce { nth with right = { slice.third with id = 2ul } }).kind = 0ul);
  assert_norm ((B.reduce { at with source = { at.source with arg1 = 9ul } }).kind = 0ul);
  assert_norm ((B.reduce { at with source = { at.source with parameters = 1ul } }).kind = 0ul);
  assert_norm ((B.reduce { slice with source = { slice.source with arity = 2ul } }).kind = 0ul)

let lemma_signed_literals () : Lemma True =
  let neg = { slice with right = { slice.right with op = 81ul; arity = 1ul;
                                  parameters = 0ul; arg0 = 6ul };
                        right0 = { slice.third with id = 6ul } } in
  assert_norm ((B.reduce neg).kind = 309ul);
  assert_norm ((B.reduce { neg with right0 = { neg.right0 with id = 7ul } }).kind = 0ul);
  let count = { slice with third = { slice.third with op = 81ul; arity = 1ul;
                                    parameters = 0ul; arg0 = 6ul };
                          bound = { slice.third with id = 6ul } } in
  assert_norm ((B.reduce count).kind = 309ul);
  assert_norm ((B.reduce { count with bound = { count.bound with number_valid = false } }).kind = 0ul)

let nested : request =
  { slice with
    left = { slice.left with op = 100ul; arity = 3ul; arg0 = 4ul; arg1 = 6ul; arg2 = 5ul };
    factor = { slice.left with id = 4ul };
    atom = { slice.right with id = 6ul };
    third = { slice.third with op = 0ul; arity = 0ul; parameters = 0ul } }
let nested_length =
  { nested with third = { nested.third with op = 91ul; arity = 1ul; arg0 = 4ul };
                left = { nested.left with arg2 = 7ul } }

let lemma_outer_extract () : Lemma True =
  assert_norm ((B.reduce nested).result = 1ul);
  assert_norm ((B.reduce nested_length).result = 1ul);
  assert_norm ((B.reduce { nested with third = { nested.third with number = I.int_to_t (-2) } }).result = 1ul);
  assert_norm ((B.reduce { nested with left = { nested.left with arg2 = 7ul } }).kind = 0ul);
  assert_norm ((B.reduce { nested_length with third = { nested_length.third with arg0 = 8ul } }).kind = 0ul);
  assert_norm ((B.reduce { nested with left = { nested.left with arg0 = 8ul } }).kind = 0ul);
  assert_norm ((B.reduce { nested with left = { nested.left with arg1 = 8ul } }).kind = 0ul);
  assert_norm ((B.reduce { nested with left = { nested.left with arity = 2ul } }).kind = 0ul);
  assert_norm ((B.reduce { nested with left = { nested.left with parameters = 1ul } }).kind = 0ul);
  assert_norm ((B.reduce { nested with factor = { nested.factor with width = 21ul } }).kind = 0ul);
  assert_norm ((B.reduce { nested with atom = { nested.atom with sort_tag = 5ul } }).kind = 0ul);
  assert_norm (not (B.checked nested { (B.reduce nested) with result = 4ul }))

let scaled : request =
  { slice with
    right = { slice.right with op = 3ul; arity = 2ul; parameters = 0ul;
                              arg0 = 6ul; arg1 = 7ul; number_valid = false };
    right0 = { slice.third with id = 6ul; number = I.int_to_t 3 };
    right1 = { slice.third with id = 7ul; op = 91ul; arity = 1ul; parameters = 0ul;
                               arg0 = slice.left.id; number_valid = false } }

let lemma_length_bounds () : Lemma True =
  assert_norm ((B.reduce scaled).kind = 309ul);
  let commuted = { scaled with right0 = scaled.right1; right1 = scaled.right0;
                   right = { scaled.right with arg0 = 7ul; arg1 = 6ul } } in
  assert_norm ((B.reduce commuted).kind = 309ul);
  let direct = { slice with right = { scaled.right1 with id = slice.right.id } } in
  assert_norm ((B.reduce direct).kind = 309ul);
  assert_norm ((B.reduce { direct with source = { direct.source with op = 101ul; arity = 2ul } }).kind = 309ul);
  assert_norm ((B.reduce { scaled with source = { scaled.source with op = 101ul; arity = 2ul } }).kind = 309ul);
  assert_norm ((B.reduce { scaled with right0 = { scaled.right0 with number = I.zero } }).kind = 0ul);
  assert_norm ((B.reduce { scaled with right0 = { scaled.right0 with number = I.int_to_t (-1) } }).kind = 0ul);
  assert_norm ((B.reduce { scaled with right0 = { scaled.right0 with number_valid = false } }).kind = 0ul);
  assert_norm ((B.reduce { scaled with right1 = { scaled.right1 with arg0 = 8ul } }).kind = 0ul);
  assert_norm ((B.reduce { scaled with right = { scaled.right with arg1 = 8ul } }).kind = 0ul);
  assert_norm ((B.reduce { scaled with right = { scaled.right with parameters = 1ul } }).kind = 0ul);
  assert_norm ((B.reduce { scaled with right1 = { scaled.right1 with sort_tag = 2ul } }).kind = 0ul);
  assert_norm ((B.reduce { scaled with right1 = { scaled.right1 with width = 8ul } }).kind = 0ul);
  assert_norm ((B.reduce { direct with right = { direct.right with arg0 = 8ul } }).kind = 0ul);
  assert_norm (not (B.checked scaled { (B.reduce scaled) with kind = 1ul; result = scaled.left.id }))
