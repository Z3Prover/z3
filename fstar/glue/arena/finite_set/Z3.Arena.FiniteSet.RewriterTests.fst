module Z3.Arena.FiniteSet.RewriterTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module S = Z3.Arena.FiniteSet.Rewriter
module I = FStar.Int32
open Z3.Arena.FiniteSet.Rewriter

let leaf : node = {
  id = 1ul; op = 0ul; sort_tag = 7ul; sort_id = 30ul; width = 10ul;
  arity = 0ul; parameters = 0ul; arg0 = 0ul; arg1 = 0ul;
}

let binary (op:FStar.UInt32.t) : request = {
  source = { leaf with id = 3ul; op = op; arity = 2ul; arg0 = 1ul; arg1 = 2ul };
  left = leaf; right = { leaf with id = 2ul };
  factor = { leaf with id = 4ul }; atom = { leaf with id = 5ul };
  right0 = { leaf with id = 5ul }; right1 = { leaf with id = 6ul };
}
let self (p:request) =
  { p with source = { p.source with arg1 = p.left.id }; right = p.left }
let empty_left (p:request) =
  { p with left = { p.left with op = 120ul; parameters = 1ul } }
let empty_right (p:request) =
  { p with right = { p.right with op = 120ul; parameters = 1ul } }
let subset : request =
  let p = binary 125ul in { p with source = { p.source with sort_tag = 0ul; sort_id = 11ul } }
let member : request =
  let p = binary 126ul in
  { p with source = { p.source with sort_tag = 0ul; sort_id = 11ul };
           left = { p.left with sort_tag = 1ul; sort_id = 10ul } }
let nested_member (op:FStar.UInt32.t) =
  { member with right = { member.right with op = op; arity = 2ul; arg0 = 5ul; arg1 = 6ul } }

let raw : Z3.Arena.Protocol.node = {
  id = 1ul; op = 0ul; sort_tag = 7ul; width = 10ul; arity = 0ul; parameters = 0ul;
  arg0 = 0ul; arg1 = 0ul; arg2 = 0ul; high = 0ul; low = 0ul;
  number = I.zero; number_valid = false; value = 0ul; value_valid = false;
  constant = 0ul; power = 0ul;
}
let raw_request : Z3.Arena.Protocol.request = {
  source = { raw with id = 3ul; op = 122ul; arity = 2ul; arg0 = 1ul; arg1 = 1ul };
  target = raw; left = raw; right = raw; factor = raw; atom = raw; bound = raw;
  third = raw; right0 = raw; right1 = raw;
  flat = true; extract_prop = false; elim_sign_ext = true; not_simpl = false;
  hi_div0 = true; bit2bool = true; split_concat_eq = false;
}
let sorts : S.sort_ids = {
  source_sort = 30ul; left_sort = 30ul; right_sort = 30ul; factor_sort = 30ul;
  atom_sort = 30ul; right0_sort = 30ul; right1_sort = 30ul;
}
let lemma_transport () : Lemma True =
  assert_norm ((S.transport raw_request sorts).result = 1ul);
  assert_norm ((S.transport raw_request { sorts with right_sort = 31ul }).kind = 0ul)

let lemma_structural () : Lemma True =
  assert_norm ((S.reduce (self (binary 122ul))).result = 1ul);
  assert_norm ((S.reduce (self (binary 123ul))).result = 1ul);
  assert_norm ((S.reduce (empty_left (binary 122ul))).result = 2ul);
  assert_norm ((S.reduce (empty_right (binary 122ul))).result = 1ul);
  assert_norm ((S.reduce (empty_left (binary 123ul))).result = 1ul);
  assert_norm ((S.reduce (empty_right (binary 123ul))).result = 2ul);
  assert_norm ((S.reduce (self (binary 124ul))).kind = 400ul);
  assert_norm ((S.reduce (empty_left (binary 124ul))).result = 1ul);
  assert_norm ((S.reduce (empty_right (binary 124ul))).result = 1ul)

let lemma_absorption () : Lemma True =
  let p = binary 122ul in
  let left = { p with left = { p.left with op = 123ul; arity = 2ul; arg0 = 2ul; arg1 = 5ul };
                       factor = p.right } in
  assert_norm ((S.reduce left).result = 2ul);
  assert_norm ((S.reduce { left with source = { left.source with op = 123ul };
                                   left = { left.left with op = 122ul } }).result = 2ul);
  let right = { p with right = { p.right with op = 123ul; arity = 2ul; arg0 = 1ul; arg1 = 6ul };
                        right0 = p.left } in
  assert_norm ((S.reduce right).result = 1ul);
  assert_norm (not (S.checked right { (S.reduce right) with result = 2ul }))

let lemma_subset () : Lemma True =
  assert_norm ((S.reduce (self subset)).number = I.one);
  assert_norm ((S.reduce (empty_left subset)).number = I.one);
  assert_norm ((S.reduce (empty_right subset)).kind = 310ul);
  assert_norm ((S.reduce subset).kind = 402ul);
  assert_norm (not (S.checked subset { (S.reduce subset) with operand = 2ul }))

let lemma_membership () : Lemma True =
  assert_norm ((S.reduce (empty_right member)).kind = 4ul);
  assert_norm ((S.reduce (empty_right member)).number = I.zero);
  let single = { member with right = { member.right with op = 121ul; arity = 1ul; arg0 = 5ul };
                            right0 = { member.left with id = 5ul } } in
  assert_norm ((S.reduce single).kind = 310ul /\ (S.reduce single).second = 5ul);
  assert_norm ((S.reduce (nested_member 122ul)).kind = 403ul);
  assert_norm ((S.reduce (nested_member 123ul)).opcode = 123ul);
  assert_norm ((S.reduce (nested_member 124ul)).opcode = 124ul);
  assert_norm (not (S.checked (nested_member 124ul)
                  { (S.reduce (nested_member 124ul)) with opcode = 122ul }));
  assert_norm ((S.reduce { single with right0 = { single.right0 with sort_id = 12ul } }).kind = 0ul)

let lemma_controls () : Lemma True =
  let p = self (binary 122ul) in
  assert_norm ((S.reduce { p with source = { p.source with sort_id = 31ul } }).kind = 0ul);
  assert_norm ((S.reduce { p with right = { p.right with width = 12ul } }).kind = 0ul);
  assert_norm ((S.reduce { p with source = { p.source with arg1 = 8ul } }).kind = 0ul);
  assert_norm ((S.reduce { p with source = { p.source with parameters = 1ul } }).kind = 0ul);
  assert_norm ((S.reduce { p with source = { p.source with id = 4294967295ul } }).kind = 0ul);
  assert_norm ((S.reduce (binary 122ul)).kind = 0ul);
  assert_norm ((S.reduce (binary 123ul)).kind = 0ul);
  assert_norm ((S.reduce (binary 124ul)).kind = 0ul);
  assert_norm ((S.reduce (binary 127ul)).kind = 0ul);
  assert_norm ((S.reduce { member with right = { member.right with width = 12ul } }).kind = 0ul)
