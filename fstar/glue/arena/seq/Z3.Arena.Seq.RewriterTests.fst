module Z3.Arena.Seq.RewriterTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module S = Z3.Arena.Seq.Rewriter
module I = FStar.Int32

let leaf : node = {
  id = 1ul; op = 0ul; sort_tag = 6ul; width = 20ul; arity = 0ul; parameters = 0ul;
  arg0 = 0ul; arg1 = 0ul; arg2 = 0ul; high = 0ul; low = 0ul;
  number = I.zero; number_valid = false; value = 0ul; value_valid = false;
  constant = 0ul; power = 0ul;
}

let binary (op:FStar.UInt32.t) : request = {
  source = { leaf with id = 3ul; op = op; arity = 2ul; arg0 = 1ul; arg1 = 2ul };
  target = leaf; left = leaf; right = { leaf with id = 2ul };
  atom = leaf; factor = { leaf with id = 4ul }; bound = leaf;
  third = leaf; right0 = leaf; right1 = leaf;
  flat = true; extract_prop = false; elim_sign_ext = true; not_simpl = false;
  hi_div0 = true; bit2bool = true; split_concat_eq = false;
}

let unary (op:FStar.UInt32.t) : request =
  let p = binary op in { p with source = { p.source with arity = 1ul } }
let none_left (p:request) = { p with left = { p.left with op = 92ul } }
let none_right (p:request) = { p with right = { p.right with op = 92ul } }
let all_left (p:request) = { p with left = { p.left with op = 93ul } }
let all_right (p:request) = { p with right = { p.right with op = 93ul } }
let self (p:request) =
  { p with source = { p.source with arg1 = p.left.id }; right = p.left }
let complementary (p:request) =
  { p with left = { p.left with op = 96ul; arity = 1ul; arg0 = p.right.id };
           factor = p.right }
let demorgan (op:FStar.UInt32.t) =
  let p = unary 96ul in
  { p with left = { p.left with op = op; arity = 2ul; arg0 = 4ul; arg1 = 5ul };
           atom = { leaf with id = 5ul } }

let lemma_boolean_regex_producers () : Lemma True =
  assert_norm ((S.reduce (complementary (binary 94ul))).number = I.one);
  assert_norm ((S.reduce (complementary (binary 95ul))).number = I.zero);
  assert_norm ((S.reduce (demorgan 94ul)).kind = 307ul /\
               (S.reduce (demorgan 94ul)).opcode = 95ul);
  assert_norm ((S.reduce (demorgan 95ul)).kind = 307ul /\
               (S.reduce (demorgan 95ul)).opcode = 94ul)

let lemma_difference_xor_constants () : Lemma True =
  let difference = binary 97ul in
  assert_norm ((S.reduce difference).kind = 308ul);
  assert_norm (not (S.checked difference { (S.reduce difference) with second = 1ul }));
  assert_norm ((S.reduce (self (binary 99ul))).kind = 304ul);
  assert_norm ((S.reduce (none_left (binary 99ul))).result = 2ul);
  assert_norm ((S.reduce (none_right (binary 99ul))).result = 1ul);
  let full = all_left (binary 99ul) in
  assert_norm ((S.reduce full).kind = 305ul /\ (S.reduce full).operand = 2ul);
  assert_norm (not (S.checked full { (S.reduce full) with operand = 1ul }))

let lemma_xor_complements_order () : Lemma True =
  let p = binary 99ul in
  let both = { p with left = { p.left with op = 96ul; arity = 1ul; arg0 = 4ul };
                     right = { p.right with op = 96ul; arity = 1ul; arg0 = 5ul };
                     right0 = { leaf with id = 5ul } } in
  assert_norm ((S.reduce both).kind = 306ul /\ (S.reduce both).operand = 4ul /\
               (S.reduce both).second = 5ul);
  assert_norm (not (S.checked both { (S.reduce both) with opcode = 94ul }));
  let ordered = { p with source = { p.source with arg0 = 2ul; arg1 = 1ul };
                        left = p.right; right = p.left } in
  assert_norm ((S.reduce ordered).kind = 306ul /\ (S.reduce ordered).operand = 1ul /\
               (S.reduce ordered).second = 2ul);
  assert_norm ((S.reduce p).kind = 0ul)

let lemma_demorgan_controls () : Lemma True =
  let d = demorgan 94ul in
  assert_norm (not (S.checked d { (S.reduce d) with opcode = 94ul }));
  assert_norm ((S.reduce { d with atom = { d.atom with width = 21ul } }).kind = 0ul);
  assert_norm ((S.reduce { d with atom = { d.atom with id = 6ul } }).kind = 0ul);
  assert_norm ((S.reduce { d with left = { d.left with parameters = 1ul } }).kind = 0ul)

let lemma_regex_producers () : Lemma True =
  assert_norm ((S.reduce (none_left (binary 94ul))).result = 2ul);
  assert_norm ((S.reduce (none_right (binary 94ul))).result = 1ul);
  assert_norm ((S.reduce (all_left (binary 94ul))).result = 1ul);
  assert_norm ((S.reduce (all_right (binary 94ul))).result = 2ul);
  assert_norm ((S.reduce (self (binary 94ul))).result = 1ul);
  assert_norm ((S.reduce (all_left (binary 95ul))).result = 2ul);
  assert_norm ((S.reduce (all_right (binary 95ul))).result = 1ul);
  assert_norm ((S.reduce (none_left (binary 95ul))).result = 1ul);
  assert_norm ((S.reduce (none_right (binary 95ul))).result = 2ul);
  assert_norm ((S.reduce (self (binary 95ul))).result = 1ul)

let lemma_complement_difference_producers () : Lemma True =
  assert_norm ((S.reduce (none_left (unary 96ul))).kind = 304ul);
  assert_norm ((S.reduce (none_left (unary 96ul))).number = I.one);
  assert_norm ((S.reduce (all_left (unary 96ul))).kind = 304ul /\
               (S.reduce (all_left (unary 96ul))).number = I.zero);
  let double = { (unary 96ul) with left = { leaf with op = 96ul; arity = 1ul; arg0 = 4ul } } in
  assert_norm ((S.reduce double).result = 4ul);
  assert_norm ((S.reduce (none_left (binary 97ul))).kind = 304ul);
  assert_norm ((S.reduce (all_right (binary 97ul))).kind = 304ul);
  assert_norm ((S.reduce (self (binary 97ul))).kind = 304ul);
  assert_norm ((S.reduce (none_right (binary 97ul))).result = 1ul)

let seq_concat : request =
  let p = binary 90ul in
  { p with source = { p.source with sort_tag = 5ul; width = 10ul };
           left = { p.left with sort_tag = 5ul; width = 10ul };
           right = { p.right with sort_tag = 5ul; width = 10ul } }
let seq_length : request =
  { seq_concat with source = { seq_concat.source with sort_tag = 1ul; width = 0ul;
                                                     op = 91ul; arity = 1ul } }

let lemma_sequence_producers () : Lemma True =
  assert_norm ((S.reduce { seq_concat with source = { seq_concat.source with arity = 1ul } }).result = 1ul);
  assert_norm ((S.reduce { seq_concat with left = { seq_concat.left with op = 88ul } }).result = 2ul);
  assert_norm ((S.reduce { seq_concat with right = { seq_concat.right with op = 88ul } }).result = 1ul);
  let empty = { seq_length with left = { seq_length.left with op = 88ul } } in
  let unit = { seq_length with left = { seq_length.left with op = 89ul; arity = 1ul } } in
  assert_norm ((S.reduce empty).kind = 302ul /\ (S.reduce empty).number = I.zero);
  assert_norm ((S.reduce unit).kind = 302ul /\ (S.reduce unit).number = I.one);
  assert_norm (not (S.checked unit { (S.reduce unit) with number = I.zero }));
  assert_norm (not (S.checked empty { (S.reduce empty) with kind = 304ul }));
  assert_norm ((S.reduce seq_concat).kind = 0ul);
  assert_norm ((S.reduce seq_length).kind = 0ul);
  assert_norm ((S.reduce { unit with source = { unit.source with sort_tag = 2ul } }).kind = 0ul)

let lemma_rejection_controls () : Lemma True =
  let p = none_left (binary 94ul) in
  assert_norm ((S.reduce p).kind = 1ul);
  assert_norm (not (S.checked p { (S.reduce p) with result = 1ul }));
  assert_norm (not (S.checked p { (S.reduce p) with rule = 401ul }));
  assert_norm ((S.reduce { p with source = { p.source with id = 4294967295ul } }).kind = 0ul);
  assert_norm ((S.reduce { p with left = { p.left with id = 4294967295ul } }).kind = 0ul);
  assert_norm ((S.reduce { p with source = { p.source with arg0 = 8ul } }).kind = 0ul);
  assert_norm ((S.reduce { p with source = { p.source with arg1 = 8ul } }).kind = 0ul);
  assert_norm ((S.reduce { p with source = { p.source with arity = 3ul } }).kind = 0ul)

let lemma_sort_controls () : Lemma True =
  let p = none_left (binary 94ul) in
  assert_norm ((S.reduce { p with source = { p.source with parameters = 1ul } }).kind = 0ul);
  assert_norm ((S.reduce { p with left = { p.left with sort_tag = 5ul } }).kind = 0ul);
  assert_norm ((S.reduce { p with left = { p.left with width = 21ul } }).kind = 0ul);
  assert_norm ((S.reduce { p with right = { p.right with width = 21ul } }).kind = 0ul);
  assert_norm ((S.reduce { p with left = { p.left with arity = 1ul } }).kind = 0ul)

let lemma_fallback_controls () : Lemma True =
  assert_norm ((S.reduce (binary 94ul)).kind = 0ul);
  assert_norm ((S.reduce (binary 95ul)).kind = 0ul);
  assert_norm ((S.reduce (binary 98ul)).kind = 0ul);
  assert_norm ((S.reduce (unary 94ul)).kind = 0ul);
  assert_norm ((S.reduce (unary 95ul)).kind = 0ul);
  assert_norm ((S.reduce (unary 98ul)).kind = 0ul);
  assert_norm ((S.reduce (unary 96ul)).kind = 0ul);
  let complement = none_left (unary 96ul) in
  assert_norm (not (S.checked complement { (S.reduce complement) with number = I.zero }));
  let double = { (unary 96ul) with left = { leaf with op = 96ul; arity = 1ul; arg0 = 4ul } } in
  assert_norm ((S.reduce { double with factor = { double.factor with width = 21ul } }).kind = 0ul);
  assert_norm ((S.reduce { double with factor = { double.factor with id = 5ul } }).kind = 0ul)
