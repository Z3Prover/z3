module Z3.Arena.RewriterTests

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module I = FStar.Int32
module B = Z3.Arena.Bool.Rewriter
module A = Z3.Arena.Arith.Rewriter
module V = Z3.Arena.Bv.Rewriter
module C = Z3.Arena.Bv.Certificates

let empty : node = {
  id = 0ul; op = 0ul; sort_tag = 4ul; width = 0ul; arity = 0ul; parameters = 0ul;
  arg0 = 0ul; arg1 = 0ul; arg2 = 0ul; high = 0ul; low = 0ul; number = I.zero; number_valid = false;
  value = 0ul; value_valid = false; constant = 0ul; power = 0ul;
}

let not_not : request = {
  source = { empty with id = 3ul; op = 1ul; sort_tag = 0ul; arity = 1ul; arg0 = 2ul };
  target = { empty with id = 1ul; sort_tag = 0ul };
  left = { empty with id = 2ul; op = 1ul; sort_tag = 0ul; arity = 1ul; arg0 = 1ul };
  right = empty; atom = empty; factor = empty; bound = empty;
  third = empty; right0 = empty; right1 = empty;
  flat = true; extract_prop = false; elim_sign_ext = true; not_simpl = false;
  hi_div0 = true; bit2bool = true; split_concat_eq = false;
}

let add_zero : request = {
  source = { empty with id = 3ul; op = 2ul; sort_tag = 1ul; arity = 2ul; arg0 = 1ul; arg1 = 2ul };
  target = { empty with id = 1ul; sort_tag = 1ul };
  left = { empty with id = 1ul; sort_tag = 1ul };
  right = { empty with id = 2ul; op = 5ul; sort_tag = 1ul; parameters = 2ul; number_valid = true };
  atom = empty; factor = empty; bound = empty;
  third = empty; right0 = empty; right1 = empty;
  flat = true; extract_prop = false; elim_sign_ext = true; not_simpl = false;
  hi_div0 = true; bit2bool = true; split_concat_eq = false;
}

let rounded : request = {
  source = { empty with id = 5ul; op = 4ul; sort_tag = 0ul; arity = 2ul; arg0 = 3ul; arg1 = 4ul };
  target = { empty with id = 7ul; op = 7ul; sort_tag = 0ul; arity = 2ul; arg0 = 1ul; arg1 = 6ul };
  left = { empty with id = 3ul; op = 3ul; sort_tag = 1ul; arity = 2ul; arg0 = 2ul; arg1 = 1ul };
  right = { empty with id = 4ul; op = 6ul; sort_tag = 1ul; parameters = 2ul;
                       number = I.int_to_t 5; number_valid = true };
  atom = { empty with id = 1ul; sort_tag = 1ul };
  factor = { empty with id = 2ul; op = 6ul; sort_tag = 1ul; parameters = 2ul;
                        number = I.int_to_t 2; number_valid = true };
  bound = { empty with id = 6ul; op = 6ul; sort_tag = 1ul; parameters = 2ul;
                       number = I.int_to_t 2; number_valid = true };
  third = empty; right0 = empty; right1 = empty;
  flat = true; extract_prop = false; elim_sign_ext = true; not_simpl = false;
  hi_div0 = true; bit2bool = true; split_concat_eq = false;
}

let extract_full : request = {
  source = { empty with id = 2ul; op = 8ul; sort_tag = 3ul; arity = 1ul; parameters = 2ul;
                        arg0 = 1ul; width = 8ul; high = 7ul };
  target = { empty with id = 1ul; sort_tag = 3ul; width = 8ul };
  left = { empty with id = 1ul; sort_tag = 3ul; width = 8ul };
  right = empty; atom = empty; factor = empty; bound = empty;
  third = empty; right0 = empty; right1 = empty;
  flat = true; extract_prop = false; elim_sign_ext = true; not_simpl = false;
  hi_div0 = true; bit2bool = true; split_concat_eq = false;
}

let lemma_controls_group_0 () : Lemma True =
  assert_norm (check not_not = 1ul);
  assert_norm (check { not_not with target = { not_not.target with id = 9ul } } = 0ul);
  assert_norm (check { not_not with left = { not_not.left with sort_tag = 1ul } } = 0ul);
  assert_norm (check { not_not with source = { not_not.source with arity = 2ul } } = 0ul)

let lemma_controls_group_1 () : Lemma True =
  assert_norm (check { not_not with source = { not_not.source with op = 0ul } } = 0ul);
  assert_norm (check add_zero = 2ul);
  assert_norm (check { add_zero with right = { add_zero.right with number = I.one } } = 0ul);
  assert_norm (check { add_zero with target = { add_zero.target with sort_tag = 2ul } } = 0ul)

let lemma_controls_group_2 () : Lemma True =
  assert_norm (check rounded = 3ul);
  assert_norm (check { rounded with bound = { rounded.bound with number = I.int_to_t 3 } } = 0ul);
  assert_norm (check { rounded with factor = { rounded.factor with number = I.zero } } = 0ul);
  assert_norm (check { rounded with factor = { rounded.factor with op = 5ul } } = 0ul)

let lemma_controls_group_3 () : Lemma True =
  assert_norm (check { rounded with factor = { rounded.factor with number = I.int_to_t (-2) } } = 0ul);
  assert_norm (check { rounded with right = { rounded.right with number_valid = false } } = 0ul);
  assert_norm (check { rounded with right = { rounded.right with number = I.int_to_t (-5) };
                                   bound = { rounded.bound with number = I.int_to_t (-3) } } = 3ul);
  assert_norm (check { rounded with factor = { rounded.factor with number = I.int_to_t 2147483647 };
                                   right = { rounded.right with number = I.int_to_t 2147483647 };
                                   bound = { rounded.bound with op = 5ul; number = I.zero } } = 3ul)

let lemma_controls_group_4 () : Lemma True =
  assert_norm (check { rounded with bound = { rounded.bound with number = I.int_to_t 2147483647 } } = 0ul);
  assert_norm (check { rounded with bound = { rounded.bound with number = I.int_to_t (-2147483648) } } = 0ul);
  assert_norm (check extract_full = 4ul);
  assert_norm (check { extract_full with source = { extract_full.source with high = 6ul } } = 0ul)

let lemma_controls_group_5 () : Lemma True =
  assert_norm (check { extract_full with source = { extract_full.source with low = 1ul } } = 0ul);
  assert_norm (check { extract_full with target = { extract_full.target with width = 7ul } } = 0ul);
  assert_norm (check { extract_full with left = { extract_full.left with width = 0ul } } = 0ul);
  assert_norm (check { extract_full with target = { extract_full.target with id = 4294967295ul } } = 0ul)

let lemma_controls () : Lemma True =
  lemma_controls_group_0 ();
  lemma_controls_group_1 ();
  lemma_controls_group_2 ();
  lemma_controls_group_3 ();
  lemma_controls_group_4 ();
  lemma_controls_group_5 ()
let lemma_producer_controls () : Lemma True =
  let b = B.reduce not_not in
  assert_norm (b.rule = 1ul /\ b.kind = 1ul /\ b.result = 1ul);
  let a = A.reduce add_zero in
  assert_norm (a.rule = 2ul /\ a.kind = 1ul /\ a.result = 1ul);
  let q = A.reduce rounded in
  assert_norm (q.rule = 3ul /\ q.kind = 2ul /\ q.operand = 1ul /\ q.number = I.int_to_t 2);
  let negative = A.reduce { rounded with right = { rounded.right with number = I.int_to_t (-5) } } in
  assert_norm (negative.rule = 3ul /\ negative.number = I.int_to_t (-3));
  let v = V.reduce extract_full in
  assert_norm (v.rule = 4ul /\ v.kind = 1ul /\ v.result = 1ul);
  assert_norm ((A.reduce not_not).kind = 0ul);
  assert_norm ((B.reduce rounded).kind = 0ul);
  assert_norm ((V.reduce { extract_full with source = { extract_full.source with high = 6ul } }).kind = 0ul);
  assert_norm ((B.reduce { not_not with left = { not_not.left with arg0 = 4294967295ul } }).kind = 0ul)

let bv_request : request = {
  extract_full with
  source = { empty with id = 3ul; op = 11ul; sort_tag = 3ul; width = 8ul;
                        arity = 2ul; arg0 = 1ul; arg1 = 2ul };
  left = { empty with id = 1ul; sort_tag = 3ul; width = 8ul };
  right = { empty with id = 2ul; op = 76ul; sort_tag = 3ul; width = 8ul;
                       parameters = 2ul; constant = 1ul; value_valid = true };
}

let basic_binary (op:FStar.UInt32.t) : request = {
  not_not with
  source = { empty with id = 3ul; op = op; sort_tag = 0ul; arity = 2ul; arg0 = 1ul; arg1 = 2ul };
  left = { empty with id = 1ul; sort_tag = 0ul };
  right = { empty with id = 2ul; sort_tag = 0ul };
}
let bool_true : node = { empty with id = 2ul; sort_tag = 0ul; op = 82ul }
let bool_false : node = { bool_true with op = 83ul }
let bool_constant_right (op:FStar.UInt32.t) (n:node) : request =
  { (basic_binary op) with right = n }
let bool_self (op:FStar.UInt32.t) : request =
  let p = basic_binary op in
  { p with source = { p.source with arg1 = p.left.id }; right = p.left }

let lemma_expansion_controls () : Lemma True =
  let a = bool_constant_right 84ul bool_true in
  assert_norm ((B.reduce a).result = 1ul /\ (B.reduce a).rule = 300ul);
  assert_norm ((B.reduce (bool_constant_right 84ul bool_false)).result = 2ul);
  assert_norm ((B.reduce (bool_constant_right 85ul bool_false)).result = 1ul);
  assert_norm ((B.reduce (bool_constant_right 85ul bool_true)).result = 2ul);
  assert_norm ((B.reduce (bool_self 84ul)).result = 1ul);
  assert_norm ((B.reduce (bool_self 85ul)).result = 1ul);
  assert_norm ((B.reduce (bool_self 86ul)).kind = 4ul /\ (B.reduce (bool_self 86ul)).number = I.zero);
  assert_norm ((B.reduce (bool_constant_right 86ul bool_false)).result = 1ul);
  assert_norm ((B.reduce (bool_self 87ul)).number = I.one);
  assert_norm ((B.reduce (bool_constant_right 87ul bool_true)).number = I.one);
  assert_norm ((B.reduce (basic_binary 84ul)).kind = 0ul);
  assert_norm ((B.reduce (basic_binary 86ul)).kind = 0ul);
  assert_norm ((B.reduce { a with source = { a.source with arity = 3ul } }).kind = 0ul);
  assert_norm ((B.reduce { a with source = { a.source with parameters = 1ul } }).kind = 0ul);
  assert_norm ((B.reduce { a with source = { a.source with arg1 = 9ul } }).kind = 0ul);
  assert_norm ((B.reduce { a with right = { a.right with sort_tag = 1ul } }).kind = 0ul);
  assert_norm ((B.reduce { a with right = { a.right with id = 4294967295ul } }).kind = 0ul);
  assert_norm (not (B.checked a (existing 300ul 2ul)));
  let nt = { a with source = { a.source with op = 1ul; arity = 1ul; arg0 = 2ul }; left = bool_true } in
  assert_norm ((B.reduce nt).kind = 4ul /\ (B.reduce nt).number = I.zero);
  assert_norm ((B.reduce { nt with left = bool_false }).number = I.one);
  let ite = { a with source = { a.source with op = 52ul; arity = 3ul; arg0 = 2ul; arg1 = 1ul; arg2 = 4ul };
                    left = bool_true; right = a.left; third = { a.left with id = 4ul } } in
  assert_norm ((B.reduce ite).result = 1ul);
  assert_norm ((B.reduce { ite with left = bool_false }).result = 4ul);
  assert_norm ((B.reduce { ite with left = { bool_true with op = 0ul } }).kind = 0ul)

let lemma_arithmetic_identity_controls () : Lemma True =
  let mul = { add_zero with source = { add_zero.source with op = 3ul } } in
  assert_norm ((A.reduce mul).rule = 301ul /\ (A.reduce mul).result = 2ul);
  assert_norm ((A.reduce { mul with right = { mul.right with op = 6ul; number = I.one } }).result = 1ul);
  assert_norm ((A.reduce { mul with right = { mul.right with op = 6ul; number = I.int_to_t 2 } }).kind = 0ul);
  assert_norm ((A.reduce { mul with right = { mul.right with number_valid = false } }).kind = 0ul);
  assert_norm ((A.reduce { mul with source = { mul.source with arity = 3ul } }).kind = 0ul);
  assert_norm ((A.reduce { mul with right = { mul.right with sort_tag = 2ul } }).kind = 0ul);
  assert_norm (not (A.checked mul (existing 301ul 1ul)));
  let sub = { mul with source = { mul.source with op = 80ul } } in
  assert_norm ((A.reduce sub).result = 1ul);
  let neg = { mul with source = { mul.source with op = 81ul; arity = 1ul };
                      left = { mul.left with op = 81ul; arity = 1ul; arg0 = 4ul };
                      factor = { mul.left with id = 4ul } } in
  assert_norm ((A.reduce neg).result = 4ul);
  assert_norm ((A.reduce { neg with factor = { neg.factor with sort_tag = 2ul } }).kind = 0ul);
  assert_norm ((A.reduce { neg with factor = { neg.factor with id = 4294967295ul } }).kind = 0ul)

let power_zero : request = {
  add_zero with
  source = { add_zero.source with op = 117ul };
}
let power_one_base : request = {
  power_zero with
  left = { power_zero.left with op = 6ul; arity = 0ul; parameters = 2ul;
           number_valid = true; number = I.one };
  right = { empty with id = 2ul; sort_tag = 1ul };
}
let power_one_exponent : request = {
  power_zero with right = { power_zero.right with op = 6ul; number = I.one };
}

let lemma_power_units () : Lemma True =
  assert_norm ((A.reduce power_zero).rule = 302ul);
  assert_norm ((A.reduce power_zero).number = I.one);
  assert_norm ((A.reduce power_one_base).rule = 301ul);
  assert_norm ((A.reduce power_one_base).result = 1ul);
  assert_norm ((A.reduce power_one_exponent).rule = 301ul);
  assert_norm ((A.reduce power_one_exponent).result = 1ul);
  assert_norm (not (A.checked power_one_base (existing 301ul 2ul)));
  assert_norm (not (A.literal_checked power_zero (A.literal_plan I.zero)))

let lemma_power_shape_refusals () : Lemma True =
  assert_norm ((A.reduce { power_zero with source = { power_zero.source with arity = 3ul } }).kind = 0ul);
  assert_norm ((A.reduce { power_zero with source = { power_zero.source with parameters = 1ul } }).kind = 0ul);
  assert_norm ((A.reduce { power_zero with source = { power_zero.source with arg1 = 9ul } }).kind = 0ul);
  assert_norm ((A.reduce { power_zero with right = { power_zero.right with sort_tag = 2ul } }).kind = 0ul);
  assert_norm ((A.reduce { power_zero with right = { power_zero.right with number_valid = false } }).kind = 0ul)

let lemma_power_domain_refusals () : Lemma True =
  let real = { power_zero with source = { power_zero.source with sort_tag = 2ul };
                              left = { power_zero.left with sort_tag = 2ul };
                              right = { power_zero.right with sort_tag = 2ul } } in
  assert_norm ((A.reduce real).kind = 0ul);
  assert_norm ((A.reduce { power_one_exponent with
    right = { power_one_exponent.right with number = I.int_to_t 2 } }).kind = 0ul);
  assert_norm ((A.reduce { power_one_exponent with
    left = { power_one_exponent.left with op = 6ul; parameters = 2ul; number_valid = true; number = I.int_to_t 2 };
    right = { power_one_exponent.right with number = I.int_to_t 2 } }).kind = 0ul)

let shifting : request = { bv_request with source = { bv_request.source with op = 22ul } }
let lemma_arithmetic_expansion_controls_group_0 () : Lemma True =
  let numeral = { add_zero.right with op = 6ul; number = I.int_to_t 2 } in
  let p = { add_zero with left = { numeral with id = 1ul }; right = numeral } in
  assert_norm ((A.reduce p).kind = 302ul /\ (A.reduce p).number = I.int_to_t 4);
  let mul = { p with source = { p.source with op = 3ul } } in
  assert_norm ((A.reduce mul).number = I.int_to_t 4);
  let sub = { p with source = { p.source with op = 80ul } } in
  assert_norm ((A.reduce sub).kind = 302ul /\ (A.reduce sub).number = I.zero);
  let large = { p with left = { p.left with number = I.int_to_t 2147483647 } } in
  assert_norm ((A.reduce large).kind = 0ul)

let lemma_arithmetic_expansion_controls_group_1 () : Lemma True =
  let numeral = { add_zero.right with op = 6ul; number = I.int_to_t 2 } in
  let p = { add_zero with left = { numeral with id = 1ul }; right = numeral } in
  let mul = { p with source = { p.source with op = 3ul } } in
  let sub = { p with source = { p.source with op = 80ul } } in
  let large = { p with left = { p.left with number = I.int_to_t 2147483647 } } in
  assert_norm (not (A.literal_checked p (A.literal_plan I.zero)));
  assert_norm ((A.reduce { p with right = { p.right with number_valid = false } }).kind = 0ul);
  assert_norm ((A.reduce { p with source = { p.source with arg1 = 9ul } }).kind = 0ul);
  let sum = { p.right with op = 2ul; arity = 2ul; parameters = 0ul; arg0 = 4ul; arg1 = 5ul } in
  let d = { mul with right = sum; right0 = { p.left with id = 4ul; op = 0ul };
                                 right1 = { p.left with id = 5ul; op = 0ul } } in
  assert_norm ((A.reduce d).kind = 303ul)

let lemma_arithmetic_expansion_controls_group_2 () : Lemma True =
  let numeral = { add_zero.right with op = 6ul; number = I.int_to_t 2 } in
  let p = { add_zero with left = { numeral with id = 1ul }; right = numeral } in
  let mul = { p with source = { p.source with op = 3ul } } in
  let sub = { p with source = { p.source with op = 80ul } } in
  let large = { p with left = { p.left with number = I.int_to_t 2147483647 } } in
  let sum = { p.right with op = 2ul; arity = 2ul; parameters = 0ul; arg0 = 4ul; arg1 = 5ul } in
  let d = { mul with right = sum; right0 = { p.left with id = 4ul; op = 0ul };
                                 right1 = { p.left with id = 5ul; op = 0ul } } in
  assert_norm (not (A.distribution_checked d { (A.reduce d) with second = 6ul }));
  assert_norm ((A.reduce { d with right0 = { d.right0 with sort_tag = 2ul } }).kind = 0ul);
  let symbolic = { d with left = { d.left with op = 0ul; parameters = 0ul; number_valid = false } } in
  assert_norm ((A.reduce symbolic).kind = 303ul);
  assert_norm (A.distribution_checked symbolic (A.reduce symbolic))

let lemma_arithmetic_expansion_controls_group_3 () : Lemma True =
  let numeral = { add_zero.right with op = 6ul; number = I.int_to_t 2 } in
  let p = { add_zero with left = { numeral with id = 1ul }; right = numeral } in
  let mul = { p with source = { p.source with op = 3ul } } in
  let sub = { p with source = { p.source with op = 80ul } } in
  let large = { p with left = { p.left with number = I.int_to_t 2147483647 } } in
  let sum = { p.right with op = 2ul; arity = 2ul; parameters = 0ul; arg0 = 4ul; arg1 = 5ul } in
  let d = { mul with right = sum; right0 = { p.left with id = 4ul; op = 0ul };
                                 right1 = { p.left with id = 5ul; op = 0ul } } in
  let symbolic = { d with left = { d.left with op = 0ul; parameters = 0ul; number_valid = false } } in
  assert_norm (not (A.distribution_checked symbolic { (A.reduce symbolic) with operand = 6ul }));
  assert_norm ((A.reduce { symbolic with source = { symbolic.source with parameters = 1ul } }).kind = 0ul);
  let real = { symbolic with source = { symbolic.source with sort_tag = 2ul };
                            left = { symbolic.left with sort_tag = 2ul };
                            right = { symbolic.right with sort_tag = 2ul };
                            right0 = { symbolic.right0 with sort_tag = 2ul };
                            right1 = { symbolic.right1 with sort_tag = 2ul } } in
  assert_norm ((A.reduce real).kind = 303ul);
  assert_norm ((A.reduce { real with left = { real.left with sort_tag = 1ul } }).kind = 0ul)

let lemma_arithmetic_expansion_controls () : Lemma True =
  lemma_arithmetic_expansion_controls_group_0 ();
  lemma_arithmetic_expansion_controls_group_1 ();
  lemma_arithmetic_expansion_controls_group_2 ();
  lemma_arithmetic_expansion_controls_group_3 ()
let unary_bv_request (op width:FStar.UInt32.t) : request = {
  bv_request with
  source = { empty with id = 3ul; op = op; sort_tag = 3ul; width = width; arity = 1ul; arg0 = 1ul };
  left = { empty with id = 1ul; sort_tag = 3ul; width = width };
  right = empty;
}
let unary_add : request = unary_bv_request 11ul 8ul
let unary_add_plan : plan = V.reduce unary_add

let lemma_bv_unary_arithmetic_controls () : Lemma True =
  assert_norm (FStar.List.Tot.Base.for_all (fun w ->
    let a = unary_bv_request 11ul w in let m = unary_bv_request 13ul w in
    (V.reduce a).kind = 1ul && (V.reduce a).result = 1ul && C.checked a (V.reduce a) &&
    (V.reduce m).kind = 1ul && (V.reduce m).result = 1ul && C.checked m (V.reduce m))
    [1ul; 8ul; 65ul; 256ul]);
  assert_norm (not (C.checked unary_add { unary_add_plan with result = 9ul }));
  assert_norm (not (C.checked unary_add { unary_add_plan with operand = 9ul }));
  assert_norm (not (C.checked { unary_add with source = { unary_add.source with arity = 2ul } } unary_add_plan));
  assert_norm (not (C.checked { unary_add with source = { unary_add.source with arg0 = 9ul } } unary_add_plan));
  assert_norm ((V.reduce (unary_bv_request 11ul 0ul)).kind = 0ul);
  assert_norm ((V.reduce { unary_add with source = { unary_add.source with parameters = 1ul } }).kind = 0ul);
  assert_norm ((V.reduce { unary_add with source = { unary_add.source with arg0 = 9ul } }).kind = 0ul);
  assert_norm ((V.reduce { unary_add with left = { unary_add.left with width = 4ul } }).kind = 0ul);
  assert_norm ((V.reduce { unary_add with left = { unary_add.left with sort_tag = 1ul } }).kind = 0ul);
  assert_norm ((V.reduce { unary_add with left = { unary_add.left with id = 0ul } }).kind = 0ul)

let unary_and : request = unary_bv_request 14ul 8ul
let unary_and_plan : plan = V.reduce unary_and

let lemma_bv_unary_bitwise_controls () : Lemma True =
  assert_norm (FStar.List.Tot.Base.for_all (fun op ->
    FStar.List.Tot.Base.for_all (fun w ->
      let p = unary_bv_request op w in
      (V.reduce p).kind = 1ul && (V.reduce p).result = 1ul && C.checked p (V.reduce p))
      [1ul; 8ul; 65ul; 256ul]) [14ul; 15ul; 16ul]);
  assert_norm (not (C.checked unary_and { unary_and_plan with result = 9ul }));
  assert_norm (not (C.checked unary_and { unary_and_plan with operand = 9ul }));
  assert_norm (not (C.checked { unary_and with source = { unary_and.source with op = 79ul } } unary_and_plan));
  assert_norm (not (C.checked { unary_and with source = { unary_and.source with arg0 = 9ul } } unary_and_plan));
  assert_norm (not (C.checked { unary_and with source = { unary_and.source with parameters = 1ul } } unary_and_plan));
  assert_norm (not (C.checked { unary_and with left = { unary_and.left with width = 4ul } } unary_and_plan));
  assert_norm ((V.reduce (unary_bv_request 14ul 0ul)).kind = 0ul);
  assert_norm ((V.reduce (unary_bv_request 77ul 8ul)).kind = 0ul);
  assert_norm ((V.reduce { unary_and with source = { unary_and.source with parameters = 1ul } }).kind = 0ul);
  assert_norm ((V.reduce { unary_and with source = { unary_and.source with arg0 = 9ul } }).kind = 0ul);
  assert_norm ((V.reduce { unary_and with left = { unary_and.left with width = 4ul } }).kind = 0ul);
  assert_norm ((V.reduce { unary_and with left = { unary_and.left with sort_tag = 1ul } }).kind = 0ul)

let unary_xnor : request = unary_bv_request 79ul 8ul
let unary_xnor_plan : plan = V.reduce unary_xnor

let lemma_bv_unary_xnor_controls () : Lemma True =
  assert_norm (FStar.List.Tot.Base.for_all (fun w ->
    let p = unary_bv_request 79ul w in let r = V.reduce p in
    r.kind = 5ul && r.opcode = 9ul && r.operand = 1ul && C.checked p r)
    [1ul; 8ul; 65ul; 256ul]);
  assert_norm (not (C.checked unary_xnor { unary_xnor_plan with opcode = 10ul }));
  assert_norm (not (C.checked unary_xnor { unary_xnor_plan with operand = 9ul }));
  assert_norm (not (C.checked unary_xnor { unary_xnor_plan with result = 1ul }));
  assert_norm (not (C.checked unary_xnor { unary_xnor_plan with second = 1ul }));
  assert_norm (not (C.checked unary_xnor { unary_xnor_plan with width = 8ul }));
  assert_norm (not (C.checked { bv_request with source = { bv_request.source with op = 79ul } } unary_xnor_plan));
  assert_norm (not (C.checked { unary_xnor with source = { unary_xnor.source with parameters = 1ul } } unary_xnor_plan));
  assert_norm (not (C.checked { unary_xnor with source = { unary_xnor.source with arg0 = 9ul } } unary_xnor_plan));
  assert_norm (not (C.checked { unary_xnor with left = { unary_xnor.left with width = 4ul } } unary_xnor_plan));
  assert_norm (not (C.checked { unary_xnor with left = { unary_xnor.left with sort_tag = 1ul } } unary_xnor_plan));
  assert_norm ((V.reduce (unary_bv_request 79ul 0ul)).kind = 0ul);
  assert_norm ((V.reduce { unary_xnor with source = { unary_xnor.source with arity = 0ul } }).kind = 0ul);
  assert_norm ((V.reduce { unary_xnor with source = { unary_xnor.source with parameters = 1ul } }).kind = 0ul);
  assert_norm ((V.reduce { unary_xnor with source = { unary_xnor.source with arg0 = 9ul } }).kind = 0ul);
  assert_norm ((V.reduce { unary_xnor with left = { unary_xnor.left with width = 4ul } }).kind = 0ul);
  assert_norm ((V.reduce { unary_xnor with left = { unary_xnor.left with sort_tag = 1ul } }).kind = 0ul);
  assert_norm ((V.reduce { unary_xnor with left = { unary_xnor.left with id = 0ul } }).kind = 0ul)

let mul_all_request (width:FStar.UInt32.t) (swap:bool) : request =
  let variable = { empty with id = (if swap then 2ul else 1ul); sort_tag = 3ul; width = width } in
  let literal = { empty with id = (if swap then 1ul else 2ul); op = 76ul; sort_tag = 3ul;
                 width = width; parameters = 2ul; constant = (if width = 1ul then 6ul else 4ul) } in
  { bv_request with source = { bv_request.source with op = 13ul; width = width };
                   left = (if swap then literal else variable); right = (if swap then variable else literal) }

let mul_all : request = mul_all_request 8ul false
let mul_all_plan : plan = V.reduce mul_all

let lemma_bv_mul_all_controls () : Lemma True =
  assert_norm (FStar.List.Tot.Base.for_all (fun w ->
    FStar.List.Tot.Base.for_all (fun swap ->
      let p = mul_all_request w swap in let r = V.reduce p in
      r.kind = 5ul && r.opcode = 10ul && r.operand = (if swap then 2ul else 1ul) && C.checked p r)
      [false; true]) [2ul; 8ul; 65ul; 256ul]);
  assert_norm (FStar.List.Tot.Base.for_all (fun swap ->
    let p = mul_all_request 1ul swap in let r = V.reduce p in
    r.kind = 1ul && r.result = (if swap then 2ul else 1ul) && C.checked p r) [false; true]);
  assert_norm (not (C.checked mul_all { mul_all_plan with opcode = 9ul }));
  assert_norm (not (C.checked mul_all { mul_all_plan with operand = 2ul }));
  assert_norm (not (C.checked mul_all { mul_all_plan with second = 2ul }));
  assert_norm (not (C.checked mul_all { mul_all_plan with width = 8ul }));
  assert_norm (not (C.checked mul_all { mul_all_plan with number = I.one }));
  assert_norm (not (C.checked mul_all { mul_all_plan with rule = 104ul }));
  assert_norm (not (C.checked { mul_all with source = { mul_all.source with op = 11ul } } mul_all_plan));
  assert_norm (not (C.checked { mul_all with source = { mul_all.source with arity = 3ul } } mul_all_plan));
  assert_norm (not (C.checked { mul_all with source = { mul_all.source with parameters = 1ul } } mul_all_plan));
  assert_norm (not (C.checked { mul_all with source = { mul_all.source with arg1 = 9ul } } mul_all_plan));
  assert_norm (not (C.checked { mul_all with left = { mul_all.left with width = 4ul } } mul_all_plan));
  assert_norm (not (C.checked { mul_all with right = { mul_all.right with parameters = 0ul } } mul_all_plan));
  assert_norm (not (C.checked (mul_all_request 1ul false) mul_all_plan));
  assert_norm ((V.reduce (mul_all_request 0ul false)).kind = 0ul);
  assert_norm ((V.reduce { mul_all with source = { mul_all.source with arity = 3ul; arg2 = 1ul }; third = mul_all.left }).kind = 0ul);
  assert_norm ((V.reduce { mul_all with source = { mul_all.source with parameters = 1ul } }).kind = 0ul);
  assert_norm ((V.reduce { mul_all with source = { mul_all.source with arg1 = 9ul } }).kind = 0ul);
  assert_norm ((V.reduce { mul_all with left = { mul_all.left with width = 4ul } }).kind = 0ul);
  assert_norm ((V.reduce { mul_all with left = { mul_all.left with sort_tag = 1ul } }).kind = 0ul);
  assert_norm ((V.reduce { mul_all with right = { mul_all.right with op = 0ul } }).kind = 0ul);
  assert_norm ((V.reduce { mul_all with right = { mul_all.right with constant = 0ul } }).kind = 0ul);
  assert_norm ((V.reduce { mul_all with right = { mul_all.right with parameters = 0ul } }).kind = 0ul);
  assert_norm ((V.reduce { mul_all with right = { mul_all.right with arity = 1ul } }).kind = 0ul)

let dividing : request = { bv_request with source = { bv_request.source with op = 36ul } }
let signed_one : request = {
  bv_request with source = { bv_request.source with op = 38ul; width = 1ul };
                  left = { bv_request.left with width = 1ul };
                  right = { bv_request.right with width = 1ul; constant = 6ul; value = 1ul }
}
let comparison : request = {
  bv_request with source = { bv_request.source with op = 28ul; sort_tag = 0ul; width = 0ul }
}

let oversized_extension : request = {
  bv_request with
  source = { empty with id = 3ul; op = 19ul; sort_tag = 3ul; width = 2147483649ul;
                        arity = 1ul; parameters = 1ul; high = 1ul; arg0 = 2ul };
  left = { empty with id = 2ul; op = 19ul; sort_tag = 3ul; width = 2147483648ul;
                      arity = 1ul; parameters = 1ul; high = 2147483647ul; arg0 = 1ul };
  factor = { empty with id = 1ul; sort_tag = 3ul; width = 1ul };
  elim_sign_ext = false;
}

let malformed_slice : request = {
  extract_full with
  source = { extract_full.source with id = 3ul; arg0 = 2ul; high = 6ul };
  left = { extract_full.source with id = 2ul; arg0 = 1ul };
  factor = extract_full.left;
}

let wide_signed_concat : request = {
  bv_request with
  source = { empty with id = 3ul; op = 50ul; sort_tag = 1ul; arity = 1ul; arg0 = 2ul };
  left = { empty with id = 2ul; op = 17ul; sort_tag = 3ul; width = 2147483648ul;
                      arity = 2ul; arg0 = 4ul; arg1 = 5ul };
  factor = { empty with id = 4ul; sort_tag = 3ul; width = 2147483647ul };
  atom = { empty with id = 5ul; sort_tag = 3ul; width = 1ul };
}

let wide_nested_slice : request = {
  bv_request with
  source = { empty with id = 3ul; op = 8ul; sort_tag = 3ul; width = 1ul;
                        arity = 1ul; parameters = 2ul; arg0 = 2ul };
  left = { empty with id = 2ul; op = 8ul; sort_tag = 3ul; width = 2ul;
                      arity = 1ul; parameters = 2ul; high = 1ul; arg0 = 1ul };
  factor = { empty with id = 1ul; sort_tag = 3ul; width = 2147483648ul };
}

let overflowing_roundtrip_extension : request = {
  bv_request with
  source = { empty with id = 3ul; op = 48ul; sort_tag = 3ul; width = 2147483648ul;
                        arity = 1ul; parameters = 1ul; high = 2147483648ul; arg0 = 2ul };
  left = { empty with id = 2ul; op = 49ul; sort_tag = 1ul; arity = 1ul; arg0 = 1ul };
  factor = { empty with id = 1ul; sort_tag = 3ul; width = 2147483647ul };
}

let repeated : request = {
  bv_request with
  source = { empty with id = 3ul; op = 27ul; sort_tag = 3ul; width = 16ul;
                        arity = 1ul; parameters = 1ul; high = 2ul; arg0 = 1ul };
  left = { empty with id = 1ul; sort_tag = 3ul; width = 8ul };
}

let wide_flat_concat : request = {
  wide_signed_concat with
  source = { empty with id = 3ul; op = 17ul; sort_tag = 3ul; width = 2147483649ul;
                        arity = 2ul; arg0 = 2ul; arg1 = 5ul };
  right = wide_signed_concat.atom;
}

let wide_concat_equality : request = {
  wide_signed_concat with
  source = { empty with id = 3ul; op = 51ul; arity = 2ul; arg0 = 2ul; arg1 = 6ul };
  right = { empty with id = 6ul; sort_tag = 3ul; width = 2147483648ul };
  split_concat_eq = true;
}

let wide_bit_extract : request = {
  bv_request with
  source = { empty with id = 3ul; op = 46ul; sort_tag = 0ul; arity = 1ul; parameters = 1ul; arg0 = 2ul };
  left = { empty with id = 2ul; op = 8ul; sort_tag = 3ul; width = 1ul;
                      arity = 1ul; parameters = 2ul; arg0 = 1ul };
  factor = { empty with id = 1ul; sort_tag = 3ul; width = 2147483648ul };
}

let lemma_bv_candidate_controls () : Lemma True =
  assert_norm ((V.candidate bv_request).kind = 1ul /\ (V.candidate bv_request).result = 1ul);
  assert_norm ((V.candidate { bv_request with right = { bv_request.right with parameters = 1ul } }).kind = 0ul);
  assert_norm ((V.candidate { bv_request with right = { bv_request.right with sort_tag = 0ul } }).kind = 0ul);
  assert_norm ((V.candidate { bv_request with source = { bv_request.source with width = 16ul } }).kind = 0ul);
  assert_norm ((V.candidate { bv_request with source = { bv_request.source with op = 0ul } }).kind = 0ul);
  assert_norm ((V.candidate { bv_request with source = { bv_request.source with arg0 = 9ul } }).kind = 0ul);
  assert_norm ((V.candidate oversized_extension).kind = 0ul);
  assert_norm ((V.candidate malformed_slice).kind = 0ul);
  assert_norm ((V.candidate wide_nested_slice).kind = 0ul);
  assert_norm ((V.candidate overflowing_roundtrip_extension).kind = 0ul);
  assert_norm ((V.candidate { overflowing_roundtrip_extension with
                              source = { overflowing_roundtrip_extension.source with op = 18ul;
                                         high = 1ul; arg0 = 1ul };
                              left = overflowing_roundtrip_extension.factor }).kind = 0ul);
  assert_norm ((V.candidate wide_flat_concat).kind = 0ul);
  assert_norm ((V.candidate wide_concat_equality).kind = 0ul);
  assert_norm ((V.candidate wide_bit_extract).kind = 0ul);
  assert_norm ((V.candidate { wide_bit_extract with
                              factor = { wide_bit_extract.factor with width = 32ul } }).kind = 121ul);
  assert_norm ((V.candidate { wide_signed_concat with
                              source = { wide_signed_concat.source with op = 18ul; sort_tag = 3ul;
                                         width = 2147483648ul; parameters = 1ul } }).kind = 1ul);
  assert_norm ((V.candidate repeated).kind = 118ul);
  assert_norm ((V.candidate { repeated with source = { repeated.source with high = 0ul } }).kind = 0ul);
  assert_norm ((V.candidate { repeated with source = { repeated.source with width = 17ul } }).kind = 0ul);
  assert_norm ((V.candidate { repeated with source = { repeated.source with high = 2147483647ul;
                                                                         width = 4294967294ul };
                                          left = { repeated.left with width = 2ul } }).kind = 0ul);
  assert_norm ((V.candidate wide_signed_concat).kind = 0ul);
  assert_norm ((V.candidate { wide_signed_concat with source = { wide_signed_concat.source with op = 49ul } }).kind = 132ul);
  assert_norm ((V.candidate shifting).kind = 1ul);
  assert_norm ((V.candidate { shifting with right = { shifting.right with constant = 0ul; value = 1ul } }).kind = 148ul);
  assert_norm ((V.candidate dividing).kind = 3ul /\ (V.candidate dividing).number = I.int_to_t (-1));
  assert_norm ((V.candidate { dividing with hi_div0 = false }).kind = 134ul);
  assert_norm ((V.candidate signed_one).kind = 5ul /\ (V.candidate signed_one).opcode = 10ul);
  assert_norm ((V.candidate comparison).kind = 4ul /\ (V.candidate comparison).number = I.zero)

let certified_identity : plan = V.reduce bv_request

let zero_dividend (op:FStar.UInt32.t) : request = {
  bv_request with
  source = { bv_request.source with op = op };
  left = { bv_request.right with id = 1ul };
  right = { bv_request.left with id = 2ul };
}
let zero_remainder_checked (op:FStar.UInt32.t) : bool =
  let p = zero_dividend op in
  let r = V.reduce p in
  r.kind=3ul && r.number=I.zero && C.checked p r

let zero_remainder_rejections : bool =
  let p = zero_dividend 39ul in
  let r = V.reduce p in
  not (C.checked { p with hi_div0 = false } r) &&
  (V.candidate { p with hi_div0 = false }).kind=133ul &&
  not (C.checked (zero_dividend 38ul) r) &&
  not (C.checked { p with left = { p.left with parameters = 1ul } } r) &&
  not (C.checked p { r with number = I.one })

let lemma_zero_remainder_controls () : Lemma True =
  assert_norm (zero_remainder_checked 37ul);
  assert_norm (zero_remainder_checked 39ul);
  assert_norm (zero_remainder_checked 40ul);
  assert_norm (zero_remainder_checked 42ul);
  assert_norm (zero_remainder_checked 44ul);
  assert_norm (zero_remainder_checked 45ul);
  assert_norm zero_remainder_rejections

let fixed_ashr = { shifting with right = { shifting.right with constant = 0ul; value = 1ul } }
let fixed_ashr_plan = V.reduce fixed_ashr

let lemma_arithmetic_right_shift_controls () : Lemma True =
  assert_norm (fixed_ashr_plan.kind = 148ul /\ fixed_ashr_plan.rule = 248ul /\ fixed_ashr_plan.high = 1ul);
  assert_norm (C.checked fixed_ashr fixed_ashr_plan);
  assert_norm (not (C.checked fixed_ashr { fixed_ashr_plan with high = 2ul }));
  assert_norm (not (C.checked fixed_ashr { fixed_ashr_plan with opcode = 21ul }));
  assert_norm (not (C.checked fixed_ashr { fixed_ashr_plan with operand = 9ul }));
  assert_norm (not (C.checked fixed_ashr { fixed_ashr_plan with width = 4ul }));
  assert_norm (not (C.checked fixed_ashr { fixed_ashr_plan with result = 1ul }));
  assert_norm ((V.reduce { fixed_ashr with right = { fixed_ashr.right with value_valid = false } }).kind = 0ul);
  assert_norm ((V.reduce { fixed_ashr with right = { fixed_ashr.right with width = 4ul } }).kind = 0ul)

let lemma_bv_certificate_bindings () : Lemma True =
  assert_norm (certified_identity.kind = 1ul /\ certified_identity.result = 1ul);
  assert_norm (C.checked bv_request certified_identity);
  assert_norm (not (C.checked bv_request { certified_identity with result = 9ul }));
  assert_norm (not (C.checked bv_request { certified_identity with operand = 9ul }));
  assert_norm (not (C.checked bv_request { certified_identity with width = 1ul }));
  assert_norm (not (C.checked bv_request { certified_identity with rule = 247ul }))
