module Z3.Arena.Seq.RewriterTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Protocol
module S = Z3.Arena.Seq.Rewriter
module A = Z3.Arena.Seq.AccessPrefix
module X = Z3.Arena.Seq.Lex
module N = Z3.Arena.Seq.ClippedLength
module M = Z3.Arena.Seq.MapLength
module E = Z3.Arena.Seq.Reverse
module T = Z3.Arena.Seq.Singletons
module Y = Z3.Arena.Seq.Cancellation
module Z = Z3.Arena.Seq.Replacements
module F = Z3.Arena.Seq.Decimal
module D = Z3.Arena.Seq.Derivatives
module O = Z3.Arena.Seq.Loops
module K = Z3.Arena.Seq.StarClosures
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
let derivative_packet () : request =
  let p = binary 133ul in
  { p with
    source={ p.source with high=10ul };
    left={ p.left with sort_tag=4ul; width=11ul };
    right={ p.right with op=105ul; arity=1ul; arg0=4ul; high=10ul };
    right0={ leaf with id=4ul; sort_tag=5ul; width=10ul;
      op=90ul; arity=2ul; arg0=5ul; arg1=6ul };
    factor={ leaf with id=5ul; sort_tag=5ul; width=10ul;
      op=89ul; arity=1ul; arg0=1ul };
    atom={ leaf with id=6ul; sort_tag=5ul; width=10ul } }
let controls_derivative () : GTot bool =
  let p = derivative_packet () in
  (S.reduce p).kind = 316ul && (S.reduce p).operand = p.atom.id &&
  not (D.checked p { (S.reduce p) with operand=p.factor.id }) &&
  (S.reduce { p with source={ p.source with op=0ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with arity=1ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with parameters=1ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with arg1=9ul } }).kind = 0ul &&
  (S.reduce { p with right={ p.right with op=0ul } }).kind = 0ul &&
  (S.reduce { p with right={ p.right with width=21ul } }).kind = 0ul &&
  (S.reduce { p with right={ p.right with high=11ul } }).kind = 0ul &&
  (S.reduce { p with right0={ p.right0 with width=11ul } }).kind = 0ul &&
  (S.reduce { p with right0={ p.right0 with arg1=9ul } }).kind = 0ul &&
  (S.reduce { p with factor={ p.factor with op=0ul } }).kind = 0ul &&
  (S.reduce { p with factor={ p.factor with arg0=9ul } }).kind = 0ul &&
  (S.reduce { p with atom={ p.atom with width=11ul } }).kind = 0ul &&
  (S.reduce { p with atom={ p.atom with id=4294967295ul } }).kind = 0ul
let lemma_derivative () : Lemma True =
  assert_norm (controls_derivative ())
let cancellation_packet (prefix:bool) : request =
  let a = { leaf with id=4ul; sort_tag=5ul } in
  let b = { a with id=5ul } in
  let c = { a with id=6ul } in
  let p = binary 51ul in
  { p with source={ p.source with sort_tag=0ul; width=0ul };
    left={ a with id=1ul; op=90ul; arity=2ul; arg0=a.id; arg1=b.id };
    right={ a with id=2ul; op=90ul; arity=2ul;
      arg0=(if prefix then a.id else c.id); arg1=(if prefix then c.id else b.id) };
    factor=a; atom=b; right0=(if prefix then a else c); right1=(if prefix then c else b) }
let controls_cancellation () : GTot bool =
  let p = cancellation_packet true in
  let q = cancellation_packet false in
  (S.reduce p).kind = 310ul && (S.reduce p).operand = p.atom.id &&
  (S.reduce p).second = p.right1.id &&
  (S.reduce q).kind = 310ul && (S.reduce q).operand = q.factor.id &&
  (S.reduce q).second = q.right0.id &&
  not (Y.checked p { (S.reduce p) with second=p.factor.id }) &&
  not (Y.checked q { (S.reduce q) with operand=q.atom.id }) &&
  (S.reduce { p with source={ p.source with parameters=1ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with arg1=9ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with width=1ul } }).kind = 0ul &&
  (S.reduce { p with left={ p.left with arg0=9ul } }).kind = 0ul &&
  (S.reduce { p with right={ p.right with arg1=9ul } }).kind = 0ul &&
  (S.reduce { p with right={ p.right with parameters=1ul } }).kind = 0ul &&
  (S.reduce { p with right={ p.right with width=21ul } }).kind = 0ul &&
  (S.reduce { p with right0={ p.right0 with width=21ul } }).kind = 0ul &&
  (S.reduce { p with atom={ p.atom with sort_tag=6ul } }).kind = 0ul &&
  (S.reduce { p with right1={ p.right1 with id=4294967295ul } }).kind = 0ul &&
  (S.reduce { p with right0={ p.right0 with id=9ul };
    right={ p.right with arg0=9ul } }).kind = 0ul
let lemma_cancellation () : Lemma True =
  assert_norm (controls_cancellation ())
let global_packet () : request =
  let p = binary 129ul in
  { p with source={ p.source with sort_tag=5ul; arity=3ul; arg2=6ul };
    left={ p.left with sort_tag=5ul };
    right={ p.right with sort_tag=5ul; op=88ul };
    third={ p.third with id=6ul; sort_tag=5ul } }
let controls_global_replacement () : GTot bool =
  let p = global_packet () in
  let q = { p with source={ p.source with arg1=p.third.id }; right=p.third } in
  let r = { p with left={ p.left with op=88ul }; right={ p.right with op=0ul };
    third={ p.third with op=88ul } } in
  (S.reduce p).kind = 1ul && (S.reduce p).result = p.left.id &&
  (S.reduce q).kind = 1ul && (S.reduce q).result = q.left.id &&
  (S.reduce r).kind = 1ul && (S.reduce r).result = r.left.id &&
  (S.reduce { p with right={ p.right with parameters=1ul } }).kind = 1ul &&
  not (Z.checked p { (S.reduce p) with result=p.right.id }) &&
  (S.reduce { p with source={ p.source with op=0ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with arity=2ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with parameters=1ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with arg0=9ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with arg1=9ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with arg2=9ul } }).kind = 0ul &&
  (S.reduce { p with right={ p.right with width=21ul } }).kind = 0ul &&
  (S.reduce { p with third={ p.third with width=21ul } }).kind = 0ul &&
  (S.reduce { p with left={ p.left with sort_tag=6ul } }).kind = 0ul &&
  (S.reduce { p with right={ p.right with parameters=2ul } }).kind = 0ul &&
  (S.reduce { p with right={ p.right with arity=1ul } }).kind = 0ul &&
  (S.reduce { p with third={ p.third with id=4294967295ul } }).kind = 0ul &&
  (S.reduce { r with third={ r.third with op=0ul } }).kind = 0ul &&
  (S.reduce { p with right={ p.right with op=0ul } }).kind = 0ul
let lemma_global_replacement () : Lemma True =
  assert_norm (controls_global_replacement ())
let decimal_packet (parse:bool) : request =
  let p = unary (if parse then 131ul else 130ul) in
  { p with source={ p.source with sort_tag=(if parse then 1ul else 5ul);
      width=(if parse then 0ul else 20ul) };
    left={ p.left with sort_tag=(if parse then 5ul else 1ul);
      width=(if parse then 20ul else 0ul); op=(if parse then 88ul else 6ul);
      parameters=(if parse then 0ul else 2ul); number= -1l; number_valid=true } }
let controls_decimal () : GTot bool =
  let p = decimal_packet false in
  let q = decimal_packet true in
  let neg = { p with left={ p.left with op=81ul; arity=1ul; parameters=0ul; arg0=p.factor.id };
    factor={ p.factor with sort_tag=1ul; width=0ul; op=6ul; parameters=2ul;
      number=7l; number_valid=true } } in
  (S.reduce p).kind = 309ul &&
  (S.reduce neg).kind = 309ul &&
  (S.reduce q).kind = 302ul && (S.reduce q).number = -1l &&
  (S.reduce { q with left={ q.left with parameters=1ul } }).kind = 302ul &&
  not (F.checked p { (S.reduce p) with kind=302ul }) &&
  not (F.checked q { (S.reduce q) with number=I.zero }) &&
  (S.reduce { p with source={ p.source with arg0=9ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with parameters=1ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with sort_tag=6ul } }).kind = 0ul &&
  (S.reduce { p with left={ p.left with sort_tag=2ul } }).kind = 0ul &&
  (S.reduce { p with left={ p.left with width=1ul } }).kind = 0ul &&
  (S.reduce { p with left={ p.left with number=I.zero } }).kind = 0ul &&
  (S.reduce { p with left={ p.left with number_valid=false } }).kind = 0ul &&
  (S.reduce { neg with left={ neg.left with arg0=9ul } }).kind = 0ul &&
  (S.reduce { neg with factor={ neg.factor with number=I.zero } }).kind = 0ul &&
  (S.reduce { neg with factor={ neg.factor with width=1ul } }).kind = 0ul &&
  (S.reduce { neg with factor={ neg.factor with number_valid=false } }).kind = 0ul &&
  (S.reduce { q with source={ q.source with width=1ul } }).kind = 0ul &&
  (S.reduce { q with left={ q.left with op=89ul } }).kind = 0ul &&
  (S.reduce { q with left={ q.left with parameters=2ul } }).kind = 0ul
let lemma_decimal () : Lemma True =
  assert_norm (controls_decimal ())
let complementary (p:request) =
  { p with left = { p.left with op = 96ul; arity = 1ul; arg0 = p.right.id };
           factor = p.right }
let demorgan (op:FStar.UInt32.t) =
  let p = unary 96ul in
  { p with left = { p.left with op = op; arity = 2ul; arg0 = 4ul; arg1 = 5ul };
           atom = { leaf with id = 5ul } }

unfold let search (n:I.t) : request =
  let p = binary 113ul in
  { p with source = { p.source with sort_tag = 1ul; width = 0ul; arity = 3ul; arg2 = 4ul };
           left = { p.left with sort_tag = 5ul };
           right = { p.right with sort_tag = 5ul };
           third = { leaf with id = 4ul; op = (if n = I.zero then 5ul else 6ul);
                               sort_tag = 1ul; width = 0ul; parameters = 2ul;
                               number_valid = true; number = n } }
let controls_search_offsets () : GTot bool =
  let negative = search (-1l) in
  let minimum = search (-2147483648l) in let maximum = self (search 2147483647l) in
  (S.reduce negative).kind = 302ul && (S.reduce negative).number = -1l &&
  (S.reduce minimum).number = -1l && (S.reduce maximum).number = -1l
let controls_search_boundaries () : GTot bool =
  let p = search I.zero in
  let same = self p in
  let empty = { p with right = { p.right with op = 88ul } } in
  let last = { same with source = { same.source with op = 114ul; arity = 2ul } } in
  (S.reduce same).number = I.zero && (S.reduce same).kind = 302ul &&
  (S.reduce empty).kind = 302ul && (S.reduce empty).number = I.zero &&
  (S.reduce last).kind = 302ul && (S.reduce last).number = I.zero
let controls_search_rejections () : GTot bool =
  let p = search I.zero in let negative = search (-1l) in let same = self p in
  (S.reduce p).kind = 0ul &&
  (S.reduce { negative with third = { negative.third with number_valid = false } }).kind = 0ul &&
  (S.reduce { same with right = { same.right with width = 21ul } }).kind = 0ul &&
  (S.reduce { same with source = { same.source with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { same with source = { same.source with arg2 = 5ul } }).kind = 0ul &&
  (S.reduce { same with source = { same.source with arity = 2ul } }).kind = 0ul &&
  (S.reduce { same with third = { same.third with sort_tag = 0ul } }).kind = 0ul &&
  not (S.search_checked negative { (failed ()) with rule = 400ul; kind = 302ul; number = I.zero })
let lemma_search_offsets () : Lemma True =
  assert_norm (controls_search_offsets ())
let lemma_search_boundaries () : Lemma True =
  assert_norm (controls_search_boundaries ())
let lemma_search_rejections () : Lemma True =
  assert_norm (controls_search_rejections ())
let lemma_search () : Lemma True =
  lemma_search_offsets ();
  lemma_search_boundaries ();
  lemma_search_rejections ()

let controls_boundary_equality () : GTot bool =
  let base = binary 51ul in
  let p = { base with source = { base.source with sort_tag = 0ul; width = 0ul };
                     left = { base.left with sort_tag = 5ul; op = 88ul };
                     right = { base.right with sort_tag = 5ul; op = 89ul; arity = 1ul; arg0 = 4ul } } in
  let swapped = { p with left = p.right; right = p.left;
                        source = { p.source with arg0 = p.right.id; arg1 = p.left.id } } in
  (S.reduce p).kind = 4ul && (S.reduce p).number = I.zero &&
  (S.reduce swapped).kind = 4ul && (S.reduce swapped).number = I.zero &&
  (S.reduce { p with right = { p.right with width = 21ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arg1 = 4ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with sort_tag = 1ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with parameters = 2ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with arity = 2ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with op = 0ul; arity = 0ul } }).kind = 0ul &&
  not (S.equality_checked p { (failed ()) with rule = 400ul; kind = 4ul; number = I.one })
let lemma_boundary_equality () : Lemma True = assert_norm (controls_boundary_equality ())

let prefix_access (nary:bool) : request =
  let p = binary 103ul in
  { p with
    source = { p.source with sort_tag = 1ul; width = 0ul };
    left = { p.left with sort_tag = 5ul; op = 90ul;
                         arity = (if nary then 3ul else 2ul);
                         arg0 = 4ul; arg1 = 5ul; arg2 = 7ul };
    right = { p.right with sort_tag = 1ul; width = 0ul; op = 6ul;
                           parameters = 2ul; number_valid = true; number = I.one };
    factor = { leaf with id = 4ul; sort_tag = 5ul; op = 89ul; arity = 1ul; arg0 = 8ul };
    atom = { leaf with id = 5ul; sort_tag = 5ul; op = 89ul; arity = 1ul; arg0 = 6ul };
    bound = { leaf with id = 6ul; sort_tag = 1ul; width = 0ul };
    third = { leaf with id = 7ul; sort_tag = 5ul } }
let nested_prefix_access () : request =
  let p = prefix_access false in
  { p with
    atom = { p.atom with op = 90ul; arity = 2ul; arg0 = 7ul; arg1 = 9ul };
    third = { p.atom with id = 7ul };
    right0 = { leaf with id = 9ul; sort_tag = 5ul } }
let controls_prefix_access () : GTot bool =
  let p = prefix_access false in
  let q = prefix_access true in
  let n = nested_prefix_access () in
  (S.reduce p).kind = 1ul && (S.reduce p).result = 6ul &&
  (S.reduce q).kind = 1ul && (S.reduce q).result = 6ul &&
  (S.reduce { p with source = { p.source with op = 102ul } }).result = 6ul &&
  (S.reduce { q with source = { q.source with op = 102ul } }).result = 6ul &&
  (S.reduce n).kind = 1ul && (S.reduce n).result = 6ul &&
  (S.reduce { n with source = { n.source with op = 102ul } }).result = 6ul &&
  (S.reduce { n with left = { n.left with arity = 3ul } }).kind = 0ul &&
  (S.reduce { n with atom = { n.atom with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { n with atom = { n.atom with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { n with atom = { n.atom with arg1 = 7ul } }).kind = 0ul &&
  (S.reduce { n with third = { n.third with op = 0ul } }).kind = 0ul &&
  (S.reduce { n with third = { n.third with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { n with third = { n.third with width = 21ul } }).kind = 0ul &&
  (S.reduce { n with third = { n.third with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { n with right0 = { n.right0 with id = 7ul } }).kind = 0ul &&
  (S.reduce { n with right0 = { n.right0 with width = 21ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arity = 3ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arg1 = 9ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with sort_tag = 0ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with arity = 4ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { p with factor = { p.factor with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with factor = { p.factor with width = 21ul } }).kind = 0ul &&
  (S.reduce { p with atom = { p.atom with op = 0ul; arity = 0ul } }).kind = 0ul &&
  (S.reduce { p with atom = { p.atom with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with number = 2l } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with number_valid = false } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with width = 1ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with sort_tag = 0ul } }).kind = 0ul &&
  (S.reduce { q with third = { q.third with width = 21ul } }).kind = 0ul &&
  (S.reduce { q with third = { q.third with id = 9ul } }).kind = 0ul &&
  not (A.checked p (existing 400ul p.factor.id))
let lemma_prefix_access () : Lemma True = assert_norm (controls_prefix_access ())

let double_complement : request =
  { (unary 96ul) with left = { leaf with op = 96ul; arity = 1ul; arg0 = 4ul } }

let controls_boolean_regex_producers () : GTot bool =
  ((S.reduce (complementary (binary 94ul))).number = I.one) && (
  ((S.reduce (complementary (binary 95ul))).number = I.zero) && (
  ((S.reduce (demorgan 94ul)).kind = 307ul /\
               (S.reduce (demorgan 94ul)).opcode = 95ul) && (
  ((S.reduce (demorgan 95ul)).kind = 307ul /\
               (S.reduce (demorgan 95ul)).opcode = 94ul)

)))

let controls_difference_xor_constants () : GTot bool =
  let difference = binary 97ul in
  ((S.reduce difference).kind = 308ul) && (
  (not (S.checked difference (S.construct 308ul 95ul difference.left difference.left))) && (
  ((S.reduce (self (binary 99ul))).kind = 304ul) && (
  ((S.reduce (none_left (binary 99ul))).result = 2ul) && (
  ((S.reduce (none_right (binary 99ul))).result = 1ul) && (
  let full = all_left (binary 99ul) in
  ((S.reduce full).kind = 305ul /\ (S.reduce full).operand = 2ul) && (
  (not (S.checked full
    { (S.construct 305ul 96ul full.right full.right) with operand = 1ul }))

))))))

let controls_xor_complements_order () : GTot bool =
  let p = binary 99ul in
  let both = { p with left = { p.left with op = 96ul; arity = 1ul; arg0 = 4ul };
                     right = { p.right with op = 96ul; arity = 1ul; arg0 = 5ul };
                     right0 = { leaf with id = 5ul } } in
  ((S.reduce both).kind = 306ul /\ (S.reduce both).operand = 4ul /\
               (S.reduce both).second = 5ul) && (
  (not (S.checked both (S.construct 306ul 94ul both.factor both.right0))) && (
  let ordered = { p with source = { p.source with arg0 = 2ul; arg1 = 1ul };
                        left = p.right; right = p.left } in
  ((S.reduce ordered).kind = 306ul /\ (S.reduce ordered).operand = 1ul /\
               (S.reduce ordered).second = 2ul) && (
  ((S.reduce p).kind = 0ul)

)))

let controls_demorgan_controls () : GTot bool =
  let d = demorgan 94ul in
  (not (S.checked d (S.construct 307ul 94ul d.factor d.atom))) && (
  ((S.reduce { d with atom = { d.atom with width = 21ul } }).kind = 0ul) && (
  ((S.reduce { d with atom = { d.atom with id = 6ul } }).kind = 0ul) && (
  ((S.reduce { d with left = { d.left with parameters = 1ul } }).kind = 0ul)

)))

let controls_regex_producers () : GTot bool =
  ((S.reduce (none_left (binary 94ul))).result = 2ul) && (
  ((S.reduce (none_right (binary 94ul))).result = 1ul) && (
  ((S.reduce (all_left (binary 94ul))).result = 1ul) && (
  ((S.reduce (all_right (binary 94ul))).result = 2ul) && (
  ((S.reduce (self (binary 94ul))).result = 1ul) && (
  ((S.reduce (all_left (binary 95ul))).result = 2ul) && (
  ((S.reduce (all_right (binary 95ul))).result = 1ul) && (
  ((S.reduce (none_left (binary 95ul))).result = 1ul) && (
  ((S.reduce (none_right (binary 95ul))).result = 2ul) && (
  ((S.reduce (self (binary 95ul))).result = 1ul)

)))))))))

let controls_complement_difference_producers () : GTot bool =
  ((S.reduce (none_left (unary 96ul))).kind = 304ul) && (
  ((S.reduce (none_left (unary 96ul))).number = I.one) && (
  ((S.reduce (all_left (unary 96ul))).kind = 304ul /\
               (S.reduce (all_left (unary 96ul))).number = I.zero) && (
  ((S.reduce double_complement).result = 4ul) && (
  ((S.reduce (none_left (binary 97ul))).kind = 304ul) && (
  ((S.reduce (all_right (binary 97ul))).kind = 304ul) && (
  ((S.reduce (self (binary 97ul))).kind = 304ul) && (
  ((S.reduce (none_right (binary 97ul))).result = 1ul)

)))))))

let seq_concat : request =
  let p = binary 90ul in
  { p with source = { p.source with sort_tag = 5ul; width = 10ul };
           left = { p.left with sort_tag = 5ul; width = 10ul };
           right = { p.right with sort_tag = 5ul; width = 10ul } }
let seq_length : request =
  { seq_concat with source = { seq_concat.source with sort_tag = 1ul; width = 0ul;
                                                     op = 91ul; arity = 1ul } }

let controls_sequence_producers () : GTot bool =
  ((S.reduce { seq_concat with source = { seq_concat.source with arity = 1ul } }).result = 1ul) && (
  ((S.reduce { seq_concat with left = { seq_concat.left with op = 88ul } }).result = 2ul) && (
  ((S.reduce { seq_concat with right = { seq_concat.right with op = 88ul } }).result = 1ul) && (
  let empty = { seq_length with left = { seq_length.left with op = 88ul } } in
  let unit = { seq_length with left = { seq_length.left with op = 89ul; arity = 1ul } } in
  ((S.reduce empty).kind = 302ul /\ (S.reduce empty).number = I.zero) && (
  ((S.reduce unit).kind = 302ul /\ (S.reduce unit).number = I.one) && (
  (not (S.checked unit (S.constant 302ul false))) && (
  (not (S.checked empty (S.constant 304ul false))) && (
  ((S.reduce seq_concat).kind = 0ul) && (
  ((S.reduce seq_length).kind = 0ul) && (
  ((S.reduce { unit with source = { unit.source with sort_tag = 2ul } }).kind = 0ul)

)))))))))

let compact_request (op:FStar.UInt32.t) : request =
  { seq_length with
    left = { seq_length.left with op = op; arity = 2ul; arg0 = 4ul; arg1 = 5ul };
    factor = { seq_length.left with id = 4ul; op = 89ul; arity = 1ul };
    atom = { seq_length.left with id = 5ul; op = 89ul; arity = 1ul } }

let controls_compact_lengths () : GTot bool =
  let p = compact_request 90ul in
  let e = { p.factor with op = 88ul; arity = 0ul } in
  ((S.reduce p).number = 2l /\ (S.reduce p).kind = 302ul) && (
  (S.compact_checked p (S.reduce p)) && (
  ((S.reduce { p with factor = e }).number = I.one) && (
  ((S.reduce { p with atom = { e with id = 5ul } }).number = I.one) && (
  ((S.reduce { p with factor = e; atom = { e with id = 5ul } }).number = I.zero) && (
  let pow = { (compact_request 112ul) with
    atom = { p.atom with op = 6ul; sort_tag = 1ul; width = 0ul; arity = 0ul;
                        parameters = 2ul; number_valid = true; number = 2147483647l } } in
  ((S.reduce pow).kind = 302ul /\ (S.reduce pow).number = 2147483647l) && (
  ((S.reduce { pow with factor = e }).number = I.zero) && (
  ((S.reduce { pow with atom = { pow.atom with number = -2147483648l } }).number = I.zero) && (
  ((S.reduce { pow with atom = { pow.atom with op = 5ul; number = I.zero } }).number = I.zero) && (
  (not (S.compact_checked p (S.constant 302ul true))) && (
  ((S.reduce { p with left = { p.left with arg1 = 6ul } }).kind = 0ul) && (
  ((S.reduce { p with factor = { p.factor with width = 11ul } }).kind = 0ul) && (
  ((S.reduce { p with atom = { p.atom with parameters = 1ul } }).kind = 0ul) && (
  ((S.reduce { p with atom = { p.atom with id = 4294967295ul } }).kind = 0ul) && (
  ((S.reduce { pow with atom = { pow.atom with number_valid = false } }).kind = 0ul) && (
  ((S.reduce { pow with atom = { pow.atom with width = 1ul } }).kind = 0ul) && (
  ((S.reduce { pow with factor = { pow.factor with op = 0ul } }).kind = 0ul)

))))))))))))))))

let controls_rejection_controls () : GTot bool =
  let p = none_left (binary 94ul) in
  ((S.reduce p).kind = 1ul) && (
  (not (S.checked p (existing 400ul 1ul))) && (
  (not (S.checked p (existing 401ul 2ul))) && (
  ((S.reduce { p with source = { p.source with id = 4294967295ul } }).kind = 0ul) && (
  ((S.reduce { p with left = { p.left with id = 4294967295ul } }).kind = 0ul) && (
  ((S.reduce { p with source = { p.source with arg0 = 8ul } }).kind = 0ul) && (
  ((S.reduce { p with source = { p.source with arg1 = 8ul } }).kind = 0ul) && (
  ((S.reduce { p with source = { p.source with arity = 3ul } }).kind = 0ul)

)))))))

let controls_sort_controls () : GTot bool =
  let p = none_left (binary 94ul) in
  ((S.reduce { p with source = { p.source with parameters = 1ul } }).kind = 0ul) && (
  ((S.reduce { p with left = { p.left with sort_tag = 5ul } }).kind = 0ul) && (
  ((S.reduce { p with left = { p.left with width = 21ul } }).kind = 0ul) && (
  ((S.reduce { p with right = { p.right with width = 21ul } }).kind = 0ul) && (
  ((S.reduce { p with left = { p.left with arity = 1ul } }).kind = 0ul)

))))

let controls_fallback_controls () : GTot bool =
  ((S.reduce (binary 94ul)).kind = 0ul) && (
  ((S.reduce (binary 95ul)).kind = 0ul) && (
  ((S.reduce (binary 98ul)).kind = 0ul) && (
  ((S.reduce (unary 94ul)).kind = 0ul) && (
  ((S.reduce (unary 95ul)).kind = 0ul) && (
  ((S.reduce (unary 98ul)).kind = 0ul) && (
  ((S.reduce (unary 96ul)).kind = 0ul) && (
  let complement = none_left (unary 96ul) in
  (not (S.checked complement { (S.reduce complement) with number = I.zero })) && (
  ((S.reduce { double_complement with factor = { double_complement.factor with width = 21ul } }).kind = 0ul) && (
  ((S.reduce { double_complement with factor = { double_complement.factor with id = 5ul } }).kind = 0ul)
)))))))))

let lemma_boolean_regex_producers () : Lemma True =
  assert_norm (controls_boolean_regex_producers ())

let lemma_difference_xor_constants () : Lemma True =
  assert_norm (controls_difference_xor_constants ())

let lemma_xor_complements_order () : Lemma True =
  assert_norm (controls_xor_complements_order ())

let lemma_demorgan_controls () : Lemma True =
  assert_norm (controls_demorgan_controls ())

let lemma_regex_producers () : Lemma True =
  assert_norm (controls_regex_producers ())

let lemma_complement_difference_producers () : Lemma True =
  assert_norm (controls_complement_difference_producers ())

let lemma_sequence_producers () : Lemma True =
  assert_norm (controls_sequence_producers ())

let lemma_compact_lengths () : Lemma True =
  assert_norm (controls_compact_lengths ())

let lemma_rejection_controls () : Lemma True =
  assert_norm (controls_rejection_controls ())

let lemma_sort_controls () : Lemma True =
  assert_norm (controls_sort_controls ())

let lemma_fallback_controls () : Lemma True =
  assert_norm (controls_fallback_controls ())

let lex (op:FStar.UInt32.t) : request =
  let p = binary op in
  { p with source = { p.source with sort_tag = 0ul; width = 0ul };
           left = { p.left with sort_tag = 5ul };
           right = { p.right with sort_tag = 5ul } }

let controls_lex () : GTot bool =
  let lt = self (lex 115ul) in
  let le = self (lex 116ul) in
  let p = lex 115ul in
  let e = { p with right = { p.right with op = 88ul } } in
  (S.reduce lt).kind = 4ul && (S.reduce lt).number = I.zero &&
  (S.reduce le).kind = 4ul && (S.reduce le).number = I.one &&
  (S.reduce e).kind = 4ul && (S.reduce e).number = I.zero &&
  (S.reduce { e with right = { e.right with parameters = 1ul } }).kind = 4ul &&
  not (X.checked lt { (S.reduce lt) with number = I.one }) &&
  not (X.checked le { (S.reduce le) with number = I.zero }) &&
  not (X.checked lt { (S.reduce lt) with kind = 302ul }) &&
  (S.reduce p).kind = 0ul && (S.reduce (lex 116ul)).kind = 0ul &&
  (S.reduce { e with right = { e.right with parameters = 2ul } }).kind = 0ul &&
  (S.reduce { lt with source = { lt.source with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { lt with source = { lt.source with arity = 1ul } }).kind = 0ul &&
  (S.reduce { lt with source = { lt.source with sort_tag = 1ul } }).kind = 0ul &&
  (S.reduce { lt with source = { lt.source with width = 1ul } }).kind = 0ul &&
  (S.reduce { lt with source = { lt.source with arg1 = 9ul } }).kind = 0ul &&
  (S.reduce { lt with right = { lt.right with width = 21ul } }).kind = 0ul &&
  (S.reduce { lt with left = { lt.left with sort_tag = 1ul } }).kind = 0ul &&
  (S.reduce { lt with source = { lt.source with id = 4294967295ul } }).kind = 0ul &&
  (S.reduce { e with right = { e.right with id = 4294967295ul } }).kind = 0ul

let lemma_lex () : Lemma True =
  assert_norm (controls_lex ())

let clipped_length () : request =
  let p = unary 91ul in
  { p with
    source = { p.source with sort_tag = 1ul; width = 0ul };
    left = { p.left with sort_tag = 5ul; op = 100ul; arity = 3ul;
                         arg0 = 4ul; arg1 = 5ul; arg2 = 6ul };
    factor = { leaf with id = 4ul; sort_tag = 5ul };
    atom = { leaf with id = 5ul; sort_tag = 1ul; width = 0ul; op = 5ul;
                       parameters = 2ul; number_valid = true };
    bound = { leaf with id = 6ul; sort_tag = 1ul; width = 0ul; op = 6ul;
                        parameters = 2ul; number_valid = true; number = 5l } }

let controls_clipped_length () : GTot bool =
  let p = clipped_length () in
  (S.reduce p).kind = 312ul &&
  (S.reduce p).operand = p.factor.id && (S.reduce p).second = p.bound.id &&
  (S.reduce { p with bound = { p.bound with number = 2147483647l } }).kind = 312ul &&
  (S.reduce { p with bound = { p.bound with op = 5ul; number = I.zero } }).kind = 312ul &&
  not (N.checked p { (S.reduce p) with operand = 9ul }) &&
  not (N.checked p { (S.reduce p) with second = 9ul }) &&
  (S.reduce { p with source = { p.source with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with sort_tag = 0ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with width = 1ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with arity = 2ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with arg2 = 9ul } }).kind = 0ul &&
  (S.reduce { p with factor = { p.factor with width = 21ul } }).kind = 0ul &&
  (S.reduce { p with factor = { p.factor with id = 4294967295ul } }).kind = 0ul &&
  (S.reduce { p with atom = { p.atom with number_valid = false } }).kind = 0ul &&
  (S.reduce { p with atom = { p.atom with op = 6ul; number = I.one } }).kind = 0ul &&
  (S.reduce { p with bound = { p.bound with number_valid = false } }).kind = 0ul &&
  (S.reduce { p with bound = { p.bound with number = -1l } }).kind = 0ul &&
  (S.reduce { p with bound = { p.bound with width = 1ul } }).kind = 0ul &&
  (S.reduce { p with bound = { p.bound with sort_tag = 2ul } }).kind = 0ul

let lemma_clipped_length () : Lemma True =
  assert_norm (controls_clipped_length ())

let map_length (indexed:bool) : request =
  let p = unary 91ul in
  { p with
    source = { p.source with sort_tag = 1ul; width = 0ul };
    left = { p.left with sort_tag = 5ul; op = (if indexed then 118ul else 117ul);
                         arity = (if indexed then 3ul else 2ul);
                         arg0 = 4ul; arg1 = 5ul; arg2 = 6ul };
    factor = { leaf with id = 4ul; sort_tag = 4ul };
    atom = { leaf with id = 5ul; sort_tag = (if indexed then 1ul else 5ul);
                       width = (if indexed then 0ul else 21ul) };
    bound = { leaf with id = 6ul; sort_tag = 5ul; width = 21ul } }

let controls_map_length () : GTot bool =
  let p = map_length false in
  let q = map_length true in
  (S.reduce p).kind = 313ul && (S.reduce p).operand = p.atom.id &&
  (S.reduce q).kind = 313ul && (S.reduce q).operand = q.bound.id &&
  not (M.checked p { (S.reduce p) with operand = 9ul }) &&
  not (M.checked q { (S.reduce q) with operand = q.atom.id }) &&
  (S.reduce { p with source = { p.source with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with sort_tag = 0ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with arity = 3ul } }).kind = 0ul &&
  (S.reduce { p with factor = { p.factor with sort_tag = 1ul } }).kind = 0ul &&
  (S.reduce { p with atom = { p.atom with sort_tag = 1ul } }).kind = 0ul &&
  (S.reduce { p with atom = { p.atom with id = 4294967295ul } }).kind = 0ul &&
  (S.reduce { q with left = { q.left with arg2 = 9ul } }).kind = 0ul &&
  (S.reduce { q with atom = { q.atom with width = 1ul } }).kind = 0ul &&
  (S.reduce { q with atom = { q.atom with sort_tag = 2ul } }).kind = 0ul &&
  (S.reduce { q with bound = { q.bound with sort_tag = 6ul } }).kind = 0ul

let lemma_map_length () : Lemma True =
  assert_norm (controls_map_length ())

let reverse (op:FStar.UInt32.t) : request =
  let p = unary 119ul in
  { p with left = { p.left with op = op; arity = (if op = 119ul then 1ul else 0ul);
                               arg0 = p.factor.id } }

let controls_reverse () : GTot bool =
  let p = reverse 119ul in
  let empty = reverse 92ul in
  let full = reverse 93ul in
  (S.reduce p).kind = 1ul && (S.reduce p).result = p.factor.id &&
  (S.reduce empty).kind = 1ul && (S.reduce empty).result = empty.left.id &&
  (S.reduce full).kind = 1ul && (S.reduce full).result = full.left.id &&
  not (E.checked p { (S.reduce p) with result = p.left.id }) &&
  (S.reduce { p with source = { p.source with id = 4294967295ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arity = 2ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with sort_tag = 5ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with width = 21ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { p with factor = { p.factor with id = 4294967295ul } }).kind = 0ul &&
  (S.reduce { p with factor = { p.factor with width = 21ul } }).kind = 0ul &&
  (S.reduce { p with factor = { p.factor with sort_tag = 5ul } }).kind = 0ul &&
  (S.reduce { empty with left = { empty.left with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { full with left = { full.left with arity = 1ul } }).kind = 0ul

let lemma_reverse () : Lemma True =
  assert_norm (controls_reverse ())

let singleton_packet (reverse:bool) : request =
  let p = binary (if reverse then 119ul else 98ul) in
  { p with
    source = { p.source with high=77ul; arity=(if reverse then 1ul else 2ul) };
    left = { p.left with op=105ul; arity=1ul; high=77ul; arg0=p.factor.id };
    right = { p.right with op=105ul; arity=1ul; high=77ul; arg0=5ul };
    factor = { p.factor with sort_tag=5ul; width=77ul;
      op=(if reverse then 89ul else 0ul); arity=(if reverse then 1ul else 0ul); arg0=6ul };
    right0 = { leaf with id=5ul; sort_tag=5ul; width=77ul } }
let controls_singletons () : GTot bool =
  let p = singleton_packet false in
  let q = singleton_packet true in
  (S.reduce p).kind = 314ul && (S.reduce p).operand = p.factor.id &&
  (S.reduce p).second = p.right0.id &&
  (S.reduce q).kind = 1ul && (S.reduce q).result = q.left.id &&
  not (T.checked p { (S.reduce p) with second=p.left.id }) &&
  not (T.checked q { (S.reduce q) with result=q.factor.id }) &&
  (S.reduce { p with source={ p.source with id=4294967295ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with parameters=1ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with arg1=9ul } }).kind = 0ul &&
  (S.reduce { p with source={ p.source with arity=3ul } }).kind = 0ul &&
  (S.reduce { p with left={ p.left with arg0=9ul } }).kind = 0ul &&
  (S.reduce { p with left={ p.left with parameters=1ul } }).kind = 0ul &&
  (S.reduce { p with left={ p.left with width=21ul } }).kind = 0ul &&
  (S.reduce { p with left={ p.left with high=78ul } }).kind = 0ul &&
  (S.reduce { p with right={ p.right with arg0=9ul } }).kind = 0ul &&
  (S.reduce { p with right0={ p.right0 with width=78ul } }).kind = 0ul &&
  (S.reduce { p with right0={ p.right0 with sort_tag=1ul } }).kind = 0ul &&
  (S.reduce { p with factor={ p.factor with id=4294967295ul } }).kind = 0ul &&
  (S.reduce { q with factor={ q.factor with parameters=1ul } }).kind = 0ul &&
  (S.reduce { q with factor={ q.factor with arg0=4294967295ul } }).kind = 0ul &&
  (S.reduce { q with factor={ q.factor with arity=2ul } }).kind = 0ul
let lemma_singletons () : Lemma True =
  assert_norm (controls_singletons ())

let loop (lo hi:FStar.UInt32.t) =
  let p = unary 127ul in
  { p with source = { p.source with parameters = 2ul; high = lo; low = hi } }
let controls_loops () : GTot bool =
  let inverted = loop 4ul 2ul in
  let zero = loop 0ul 0ul in
  let one = loop 1ul 1ul in
  let empty_zero = none_left (loop 0ul 4ul) in
  let empty_positive = none_left (loop 2ul 4ul) in
  (S.reduce inverted).kind = 304ul && (S.reduce inverted).number = I.zero &&
  (S.reduce zero).kind = 311ul &&
  (S.reduce one).kind = 1ul && (S.reduce one).result = one.left.id &&
  (S.reduce empty_zero).kind = 311ul &&
  (S.reduce empty_positive).kind = 304ul &&
  (S.reduce (loop 2ul 4ul)).kind = 0ul &&
  (S.reduce { zero with source = { zero.source with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { zero with source = { zero.source with parameters = 3ul } }).kind = 0ul &&
  (S.reduce { zero with source = { zero.source with arity = 2ul } }).kind = 0ul &&
  (S.reduce { zero with source = { zero.source with arg0 = 5ul } }).kind = 0ul &&
  (S.reduce { zero with source = { zero.source with sort_tag = 5ul } }).kind = 0ul &&
  (S.reduce { zero with source = { zero.source with id = 4294967295ul } }).kind = 0ul &&
  (S.reduce { zero with left = { zero.left with id = 4294967295ul } }).kind = 0ul &&
  (S.reduce { zero with left = { zero.left with width = 21ul } }).kind = 0ul &&
  (S.reduce { empty_zero with left = { empty_zero.left with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { empty_zero with left = { empty_zero.left with arity = 1ul } }).kind = 0ul &&
  not (O.checked inverted { (failed ()) with rule = 400ul; kind = 311ul }) &&
  not (O.checked one { (failed ()) with rule = 400ul; kind = 1ul; result = one.factor.id })
let lemma_loops () : Lemma True =
  assert_norm (controls_loops ())

let controls_star_closures () : GTot bool =
  let base = unary 109ul in
  let allchar = { base with left = { base.left with op = 128ul } } in
  let nested = unary 110ul in
  let nested = { nested with
    left = { nested.left with op = 110ul; arity = 1ul; arg0 = nested.factor.id } } in
  (S.reduce allchar).kind = 304ul && (S.reduce allchar).number = I.one &&
  (S.reduce nested).kind = 1ul && (S.reduce nested).result = nested.left.id &&
  (S.reduce base).kind = 0ul &&
  (S.reduce { allchar with source = { allchar.source with id = 4294967295ul } }).kind = 0ul &&
  (S.reduce { allchar with source = { allchar.source with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { allchar with source = { allchar.source with arity = 2ul } }).kind = 0ul &&
  (S.reduce { allchar with source = { allchar.source with arg0 = 5ul } }).kind = 0ul &&
  (S.reduce { allchar with source = { allchar.source with sort_tag = 5ul } }).kind = 0ul &&
  (S.reduce { allchar with left = { allchar.left with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { allchar with left = { allchar.left with arity = 1ul } }).kind = 0ul &&
  (S.reduce { allchar with left = { allchar.left with width = 21ul } }).kind = 0ul &&
  (S.reduce { nested with left = { nested.left with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { nested with left = { nested.left with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { nested with factor = { nested.factor with width = 21ul } }).kind = 0ul &&
  (S.reduce { nested with factor = { nested.factor with id = 4294967295ul } }).kind = 0ul &&
  not (K.checked allchar { (S.reduce allchar) with number = I.zero }) &&
  not (K.checked nested { (S.reduce nested) with result = nested.factor.id })
let lemma_star_closures () : Lemma True =
  assert_norm (controls_star_closures ())

let empty_membership (op:FStar.UInt32.t) =
  let p = binary 104ul in
  { p with source = { p.source with sort_tag = 0ul; width = 0ul };
           left = { p.left with sort_tag = 5ul; width = 10ul; op = 88ul; parameters = 1ul };
           right = { p.right with op = op; arity = 1ul; arg0 = 4ul; high = 10ul };
           right0 = { p.factor with id = 4ul } }
let controls_empty_membership () : GTot bool =
  let p = empty_membership 109ul in
  let o = empty_membership 111ul in
  (S.reduce p).kind = 4ul && (S.reduce p).number = I.one &&
  (S.reduce o).kind = 4ul && (S.reduce o).number = I.one &&
  (S.reduce { p with source = { p.source with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arity = 1ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arg1 = 9ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with sort_tag = 5ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with id = 4294967295ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with op = 89ul; arity = 1ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with arity = 1ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with parameters = 2ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with high = 11ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with op = 110ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { p with right0 = { p.right0 with width = 21ul } }).kind = 0ul &&
  (S.reduce { p with right0 = { p.right0 with id = 4294967295ul } }).kind = 0ul &&
  not (K.membership_checked p { (S.reduce p) with number = I.zero })
let lemma_empty_membership () : Lemma True =
  assert_norm (controls_empty_membership ())

let union_membership (swap:bool) =
  let p = empty_membership 109ul in
  let witness = { p.right0 with op = 105ul; arity = 1ul; arg0 = p.left.id; high = 10ul } in
  let other = { p.right0 with op = 0ul; arity = 0ul; high = 10ul } in
  let a = if swap then other else witness in
  let b = if swap then witness else other in
  { p with left = { p.left with op = 0ul; parameters = 0ul };
           right = { p.right with op = 94ul; arity = 2ul; arg0 = 4ul; arg1 = 5ul };
           right0 = { a with id = 4ul }; right1 = { b with id = 5ul } }
let controls_union_membership () : GTot bool =
  let p = union_membership false in
  let q = union_membership true in
  let generic = { p with left = { p.left with width = 30ul };
    right = { p.right with width = 40ul; high = 30ul };
    right0 = { p.right0 with width = 40ul; high = 30ul };
    right1 = { p.right1 with width = 40ul; high = 30ul } } in
  (S.reduce p).kind = 4ul && (S.reduce p).number = I.one &&
  (S.reduce q).kind = 4ul && (S.reduce q).number = I.one &&
  (S.reduce generic).kind = 4ul &&
  (S.reduce { p with source = { p.source with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arity = 1ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arg1 = 9ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with sort_tag = 5ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with id = 4294967295ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with high = 11ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with op = 95ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with right0 = { p.right0 with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { p with right0 = { p.right0 with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with right0 = { p.right0 with high = 11ul } }).kind = 0ul &&
  (S.reduce { p with right1 = { p.right1 with width = 21ul } }).kind = 0ul &&
  (S.reduce { p with right1 = { p.right1 with high = 11ul } }).kind = 0ul &&
  (S.reduce { p with right1 = { p.right1 with id = 4294967295ul } }).kind = 0ul &&
  not (K.union_membership_checked p { (S.reduce p) with number = I.zero })
let lemma_union_membership () : Lemma True =
  assert_norm (controls_union_membership ())

let nonempty (singleton swap:bool) =
  let p = binary 51ul in
  let body = { p.factor with sort_tag = (if singleton then 5ul else 6ul);
    width = (if singleton then 10ul else 20ul); high = 10ul } in
  let witness = { p.left with op = (if singleton then 105ul else 109ul);
    arity = 1ul; arg0 = body.id; high = 10ul } in
  let empty = { p.right with op = 92ul; high = 10ul; parameters = 1ul } in
  let left = if swap then empty else witness in
  let right = if swap then witness else empty in
  { p with source = { p.source with sort_tag = 0ul; width = 0ul };
    left = { left with id = p.left.id }; right = { right with id = p.right.id };
    factor = body; right0 = body }
let controls_nonempty () : GTot bool =
  let p = nonempty false false in
  let q = nonempty true false in
  let reversed = nonempty false true in
  let reversed_singleton = nonempty true true in
  (S.reduce p).kind = 4ul && (S.reduce p).number = I.zero &&
  (S.reduce q).kind = 4ul && (S.reduce q).number = I.zero &&
  (S.reduce reversed).kind = 4ul && (S.reduce reversed_singleton).kind = 4ul &&
  (S.reduce { p with left = { p.left with id = 0ul };
    source = { p.source with arg0 = 0ul } }).kind = 4ul &&
  (S.reduce { p with source = { p.source with id = 4294967295ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arity = 1ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arg1 = 9ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with width = 20ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with sort_tag = 1ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with parameters = 1ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with op = 110ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with op = 93ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with parameters = 2ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with high = 11ul } }).kind = 0ul &&
  (S.reduce { p with factor = { p.factor with high = 11ul } }).kind = 0ul &&
  (S.reduce { p with factor = { p.factor with width = 21ul } }).kind = 0ul &&
  (S.reduce { p with factor = { p.factor with id = 4294967295ul } }).kind = 0ul &&
  (S.reduce { q with factor = { q.factor with width = 11ul } }).kind = 0ul &&
  (S.reduce { q with factor = { q.factor with sort_tag = 6ul } }).kind = 0ul &&
  (S.reduce { reversed with right0 = { reversed.right0 with high = 11ul } }).kind = 0ul &&
  not (K.nonempty_checked p { (S.reduce p) with number = I.one })
let lemma_nonempty () : Lemma True =
  assert_norm (controls_nonempty ())

let zero_loop (unbounded swap:bool) =
  let p = nonempty false swap in
  let loop (n:node) =
    { n with op = 127ul; parameters = (if unbounded then 1ul else 2ul);
      high = 0ul; low = 4ul } in
  if swap then { p with right = loop p.right }
  else { p with left = loop p.left }
let controls_zero_loop () : GTot bool =
  let p = zero_loop false false in
  let q = zero_loop true true in
  (S.reduce p).kind = 4ul && (S.reduce p).number = I.zero &&
  (S.reduce q).kind = 4ul &&
  (S.reduce (zero_loop false true)).kind = 4ul &&
  (S.reduce (zero_loop true false)).kind = 4ul &&
  (S.reduce { p with left = { p.left with low = 0ul } }).kind = 4ul &&
  (S.reduce { p with left = { p.left with low = 4294967295ul } }).kind = 4ul &&
  (S.reduce { p with right = { p.right with high = 77ul } }).kind = 4ul &&
  (S.reduce { p with left = { p.left with high = 1ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with parameters = 0ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with parameters = 3ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with arity = 2ul } }).kind = 0ul &&
  (S.reduce { p with left = { p.left with arg0 = 9ul } }).kind = 0ul &&
  (S.reduce { p with factor = { p.factor with width = 21ul } }).kind = 0ul &&
  (S.reduce { p with factor = { p.factor with sort_tag = 5ul } }).kind = 0ul &&
  (S.reduce { p with right = { p.right with parameters = 2ul } }).kind = 0ul &&
  (S.reduce { p with source = { p.source with arg1 = 9ul } }).kind = 0ul &&
  (S.reduce { q with right0 = { q.right0 with id = 4294967295ul } }).kind = 0ul &&
  not (O.nonempty_checked p { (S.reduce p) with number = I.one })
let lemma_zero_loop () : Lemma True =
  assert_norm (controls_zero_loop ())
