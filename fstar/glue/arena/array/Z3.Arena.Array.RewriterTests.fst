module Z3.Arena.Array.RewriterTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Array.Rewriter
module I = FStar.Int32
module U = FStar.UInt32

let leaf : node = {
  id = 1ul; op = 0ul; sort = 200ul; kind = 2ul; dims = 1ul;
  domain = 100ul; domain_kind = 1ul; range = 300ul; range_kind = 3ul;
  domain2 = 0ul; domain2_kind = 3ul;
  arity = 0ul; parameters = 0ul; arg0 = 0ul; arg1 = 0ul; arg2 = 0ul; last = 0ul;
  number = I.zero; number_valid = false;
  function_id = 0ul; function_arity = 0ul; function_domain = 0ul; function_domain2 = 0ul; function_range = 0ul;
  function_op = 0ul;
}
let index_node = { leaf with id = 10ul; sort = 100ul; kind = 1ul; dims = 0ul }
let value_node = { leaf with id = 20ul; sort = 300ul; kind = 3ul; dims = 0ul }
let read : request = {
  source = { value_node with id = 2ul; op = 1ul; arity = 2ul; arg0 = 1ul; arg1 = 10ul };
  a = { leaf with op = 2ul; arity = 3ul; arg0 = 3ul; arg1 = 10ul; arg2 = 20ul; last = 20ul };
  i = index_node; v = value_node; base = { leaf with id = 3ul };
  si = index_node; sv = value_node; other0 = leaf; other1 = index_node;
  deep0 = leaf; deep1 = index_node; deep2 = value_node;
  j = index_node; sj = index_node; oj = index_node; dj = index_node;
  private_store = false; blast = false; expand_store = true; expand_ite = true;
  sort_store = false; index_before = false;
}
let different = {
  read with i = { index_node with op = 9ul; number_valid = true };
            si = { index_node with id = 11ul; op = 9ul; number_valid = true; number = I.one };
            a = { read.a with arg1 = 11ul };
}
let unknown = {
  read with si = { index_node with id = 11ul }; a = { read.a with arg1 = 11ul };
}
let write : request = {
  read with source = { leaf with id = 2ul; op = 2ul; arity = 3ul; arg0 = 1ul;
                                 arg1 = 10ul; arg2 = 30ul; last = 30ul };
            v = { value_node with id = 30ul };
}
let const_read = {
  read with a = { leaf with op = 3ul; arity = 1ul; parameters = 1ul; arg0 = 20ul };
            base = value_node;
}
let const_write = {
  write with a = const_read.a; base = value_node; v = value_node;
             source = { write.source with arg2 = 20ul; last = 20ul };
}
let back_write = {
  write with a = leaf; v = { write.v with op = 1ul; arity = 2ul; arg0 = 1ul; arg1 = 10ul };
             other0 = leaf; other1 = index_node;
}
let mapped = {
  const_read with source = { leaf with id = 2ul; op = 4ul; arity = 1ul; parameters = 1ul;
                                      arg0 = 1ul; function_id = 77ul; function_arity = 1ul;
                                      function_domain = 300ul; function_range = 300ul };
}
let eq = {
  read with source = { read.source with op = 6ul; kind = 0ul; arg1 = 3ul };
            i = read.base;
}
let const_eq = {
  eq with a = const_read.a; base = value_node;
          i = { const_read.a with id = 3ul; arg0 = 30ul };
          other0 = { value_node with id = 30ul };
}
let set_identity = {
  read with source = { leaf with id = 2ul; op = 10ul; arity = 1ul; parameters = 1ul;
                                 arg0 = 1ul; range_kind = 0ul };
            a = { leaf with range_kind = 0ul };
}

let lemma_positive () : Lemma True =
  assert_norm (classify read = 1ul);
  assert_norm (classify different = 2ul);
  assert_norm (classify unknown = 3ul);
  assert_norm (classify const_read = 4ul);
  assert_norm (classify { read with a = { read.a with op = 5ul };
                                   base = { read.base with kind = 0ul };
                                   si = { leaf with id = 10ul }; sv = { leaf with id = 20ul } } = 5ul);
  assert_norm (classify write = 6ul);
  assert_norm (classify const_write = 7ul);
  assert_norm (classify back_write = 8ul);
  assert_norm (classify mapped = 9ul);
  assert_norm (classify const_eq = 10ul);
  assert_norm (classify eq = 11ul);
  assert_norm (classify set_identity = 12ul);
  assert_norm (classify { set_identity with source = { set_identity.source with op = 11ul;
                                                                            parameters = 0ul } } = 12ul)

let lemma_guards () : Lemma True =
  assert_norm (classify { unknown with private_store = true } = 0ul);
  assert_norm (classify { unknown with expand_store = false } = 0ul);
  assert_norm (classify { unknown with expand_store = false; blast = true } = 3ul);
  assert_norm (classify { unknown with base = { unknown.base with op = 2ul } } = 0ul);
  assert_norm (classify { unknown with expand_store = false; base = { unknown.base with op = 3ul } } = 3ul);
  assert_norm (classify { read with source = { read.source with parameters = 1ul } } = 0ul);
  assert_norm (classify { read with source = { read.source with arg1 = 99ul } } = 0ul);
  assert_norm (classify { read with a = { read.a with domain_kind = 3ul } } = 0ul);
  assert_norm (classify { read with i = { read.i with sort = 999ul } } = 0ul);
  assert_norm (classify { read with sv = { read.sv with sort = 999ul } } = 0ul);
  assert_norm (classify { mapped with source = { mapped.source with function_domain = 999ul } } = 0ul);
  assert_norm (classify { const_eq with i = { const_eq.i with sort = 999ul } } = 0ul);
  assert_norm (classify { read with a = { read.a with dims = 2ul } } = 0ul);
  assert_norm (classify { set_identity with source = { set_identity.source with parameters = 0ul } } = 0ul);
  assert_norm (classify { set_identity with source = { set_identity.source with op = 11ul } } = 0ul);
  assert_norm (classify { read with a = { read.a with op = 0ul } } = 0ul)

let lemma_multidimensional_constants () : Lemma True =
  assert_norm (classify { const_read with a = { const_read.a with dims = 2ul };
                                         source = { const_read.source with arity = 3ul } } = 4ul);
  assert_norm (classify { const_write with a = { const_write.a with dims = 2ul };
                      source = { const_write.source with dims = 2ul; arity = 4ul } } = 7ul);
  assert_norm (classify { const_eq with a = { const_eq.a with dims = 2ul };
                                      i = { const_eq.i with dims = 2ul } } = 10ul)

let map_read = {
  read with a = { mapped.source with id = 1ul; arg0 = 3ul }; base = read.base;
}
let function_read = {
  map_read with a = { map_read.a with op = 12ul; arity = 0ul; function_domain = 100ul };
}
let ordered = {
  write with a = different.a; i = different.i; si = different.si;
             sort_store = true; index_before = true;
}
let overwritten = {
  write with a = { write.a with arg1 = 11ul }; si = { index_node with id = 11ul };
             base = { read.a with id = 3ul; arg0 = 4ul };
             deep0 = { leaf with id = 4ul }; deep1 = index_node; deep2 = value_node;
}
let bool_array (id:U.t) : node = { leaf with id = id; range_kind = 0ul }
let bool_map (id arity op first second:U.t) : node = {
  (bool_array id) with op = 4ul; arity = arity; parameters = 1ul;
    arg0 = first; arg1 = second; function_id = 77ul; function_arity = arity;
    function_domain = 300ul; function_range = 300ul; function_op = op;
}
let bool_inputs = {
  read with source = bool_map 4ul 2ul 2ul 1ul 2ul;
            a = bool_array 1ul; i = bool_array 2ul; base = bool_array 3ul;
}
let double_not = {
  bool_inputs with source = bool_map 4ul 1ul 1ul 1ul 0ul;
                   a = bool_map 1ul 1ul 1ul 3ul 0ul;
}
let absorption = {
  bool_inputs with i = bool_map 2ul 2ul 2ul 1ul 3ul;
                   other0 = bool_array 1ul; other1 = bool_array 3ul;
}
let contradiction = { bool_inputs with i = bool_map 2ul 1ul 1ul 1ul 0ul }
let negated_nested = {
  bool_inputs with i = bool_map 2ul 1ul 1ul 5ul 0ul;
                   other0 = bool_map 5ul 2ul 2ul 1ul 3ul;
                   deep0 = bool_array 1ul; deep1 = bool_array 3ul;
}
let union = { bool_inputs with source = { bool_inputs.source with op = 10ul } }
let difference = {
  bool_inputs with source = { bool_inputs.source with op = 13ul; parameters = 0ul };
}
let subset = {
  bool_inputs with source = { bool_inputs.source with op = 14ul; parameters = 0ul;
                                                     kind = 0ul; sort = 300ul };
}

let lemma_extended_positive () : Lemma True =
  assert_norm (classify map_read = 13ul);
  assert_norm (classify function_read = 14ul);
  assert_norm (classify ordered = 15ul);
  assert_norm (classify overwritten = 16ul);
  assert_norm (classify double_not = 17ul);
  assert_norm (classify absorption = 18ul);
  assert_norm (classify contradiction = 19ul);
  assert_norm (classify negated_nested = 20ul);
  assert_norm (classify union = 21ul);
  assert_norm (classify difference = 22ul);
  assert_norm (classify subset = 23ul)

let lemma_extended_read_guards () : Lemma True =
  assert_norm (classify { map_read with a = { map_read.a with function_domain = 999ul } } = 0ul);
  assert_norm (classify { function_read with a = { function_read.a with function_domain = 999ul } } = 0ul)

let lemma_extended_store_guards () : Lemma True =
  assert_norm (classify { ordered with sort_store = false } = 0ul);
  assert_norm (classify { ordered with index_before = false } = 0ul);
  assert_norm (classify { overwritten with deep0 = { overwritten.deep0 with sort = 999ul } } = 0ul);
  assert_norm (classify { overwritten with deep1 = { overwritten.deep1 with id = 99ul } } = 0ul)

let lemma_extended_map_guards () : Lemma True =
  assert_norm (classify { double_not with a = { double_not.a with function_op = 0ul } } = 0ul);
  assert_norm (classify { absorption with i = { absorption.i with parameters = 0ul } } = 0ul);
  assert_norm (classify { contradiction with i = { contradiction.i with arg0 = 99ul } } = 0ul);
  assert_norm (classify { negated_nested with deep0 = { negated_nested.deep0 with sort = 999ul } } = 0ul)

let lemma_extended_set_guards () : Lemma True =
  assert_norm (classify { union with source = { union.source with parameters = 0ul } } = 0ul);
  assert_norm (classify { difference with source = { difference.source with parameters = 1ul } } = 0ul);
  assert_norm (classify { subset with source = { subset.source with sort = 999ul } } = 0ul)

let two (n:node) : node =
  if n.kind = 2ul then { n with dims = 2ul; domain2 = 100ul; domain2_kind = 1ul } else n
let second = { index_node with id = 12ul }
let lift (p:request) : request = {
  p with source = two p.source; a = two p.a; i = two p.i; v = two p.v;
    base = two p.base; si = two p.si; sv = two p.sv;
    other0 = two p.other0; other1 = two p.other1;
    deep0 = two p.deep0; deep1 = two p.deep1; deep2 = two p.deep2;
    j = second; sj = second; oj = second; dj = second;
}
let read2 = {
  (lift read) with source = { read.source with arity = 3ul; arg2 = 12ul };
                  a = { (two read.a) with arity = 4ul; arg2 = 12ul };
}
let different2 = {
  read2 with source = { read2.source with arg2 = 13ul };
             j = { second with id = 13ul; op = 9ul; number_valid = true };
             sj = { second with op = 9ul; number_valid = true; number = I.one };
}
let unknown2 = {
  read2 with source = { read2.source with arg2 = 13ul }; j = { second with id = 13ul };
}
let write2 = {
  (lift write) with source = { (two write.source) with arity = 4ul; arg2 = 12ul };
                   a = read2.a;
}
let map_read2 = {
  read2 with a = { (two map_read.a) with arg0 = 3ul }; base = two read.base;
}
let choice_read2 = {
  read2 with a = { (two read.a) with op = 5ul; arity = 3ul; arg2 = 20ul };
             base = { read.base with kind = 0ul };
             si = { (two leaf) with id = 10ul }; sv = { (two leaf) with id = 20ul };
}
let ordered2 = {
  write2 with a = { write2.a with arg2 = 13ul };
              sj = { second with id = 13ul; op = 9ul; number_valid = true; number = I.one };
              j = { second with op = 9ul; number_valid = true };
              sort_store = true; index_before = true;
}
let overwritten2 = {
  write2 with a = { write2.a with arg1 = 11ul };
              si = { index_node with id = 11ul };
              base = { read2.a with id = 3ul; arg0 = 4ul };
              deep0 = { (two leaf) with id = 4ul }; deep1 = index_node; deep2 = value_node;
}
let back_write2 = {
  write2 with a = two leaf;
              v = { write.v with op = 1ul; arity = 3ul; arg0 = 1ul; arg1 = 10ul; arg2 = 12ul };
              other0 = two leaf; other1 = index_node;
}

let lemma_two_index_positive () : Lemma True =
  assert_norm (classify read2 = 1ul);
  assert_norm (classify different2 = 2ul);
  assert_norm (classify unknown2 = 3ul);
  assert_norm (classify map_read2 = 13ul);
  assert_norm (classify choice_read2 = 5ul);
  assert_norm (classify write2 = 6ul);
  assert_norm (classify ordered2 = 15ul);
  assert_norm (classify overwritten2 = 16ul);
  assert_norm (classify back_write2 = 8ul);
  assert_norm (classify (lift mapped) = 9ul)

let lemma_two_index_link_guards () : Lemma True =
  assert_norm (classify { read2 with j = { second with sort = 999ul } } = 0ul);
  assert_norm (classify { read2 with sj = { second with sort = 999ul } } = 0ul);
  assert_norm (classify { read2 with a = { read2.a with arg2 = 99ul } } = 0ul)

let lemma_two_index_shape_guards () : Lemma True =
  assert_norm (classify { read2 with a = { read2.a with last = 99ul } } = 0ul);
  assert_norm (classify { read2 with a = { read2.a with domain2_kind = 3ul } } = 0ul);
  assert_norm (classify { read2 with a = { read2.a with dims = 3ul } } = 0ul)

let lemma_two_index_policy_guards () : Lemma True =
  assert_norm (classify { unknown2 with private_store = true } = 0ul);
  assert_norm (classify { unknown2 with expand_store = false } = 0ul);
  assert_norm (classify { ordered2 with sort_store = false } = 0ul)

let lemma_two_index_nested_guards () : Lemma True =
  assert_norm (classify { ordered2 with index_before = false } = 0ul);
  assert_norm (classify { back_write2 with v = { back_write2.v with arg2 = 99ul } } = 0ul);
  assert_norm (classify { map_read2 with base = { map_read2.base with domain2 = 999ul } } = 0ul)

let opaque_array (n:node) =
  if n.kind = 2ul then { n with domain2 = 400ul; domain2_kind = 3ul } else n
let opaque_index (n:node) =
  { n with sort = 400ul; kind = 3ul; op = 0ul; number_valid = false }
let opaque_request (p:request) : request = {
  p with source = opaque_array p.source; a = opaque_array p.a;
    i = opaque_array p.i; v = opaque_array p.v;
    base = opaque_array p.base; si = opaque_array p.si; sv = opaque_array p.sv;
    other0 = opaque_array p.other0; other1 = opaque_array p.other1;
    deep0 = opaque_array p.deep0; deep1 = opaque_array p.deep1; deep2 = opaque_array p.deep2;
    j = opaque_index p.j; sj = opaque_index p.sj;
    oj = opaque_index p.oj; dj = opaque_index p.dj;
}
let opaque_read = opaque_request read2
let opaque_different = {
  opaque_read with i = different.i; si = different.si;
                   a = { opaque_read.a with arg1 = 11ul };
}
let opaque_ordered = {
  (opaque_request write2) with i = different.i; si = different.si;
                      a = { opaque_read.a with arg1 = 11ul };
                      sort_store = true; index_before = true;
}
let opaque_single = {
  read with a = { read.a with domain = 400ul; domain_kind = 3ul };
            base = { read.base with domain = 400ul; domain_kind = 3ul };
            i = opaque_index read.i; si = opaque_index read.si;
}
let lemma_opaque_reads () : Lemma True =
  assert_norm (classify opaque_single = 1ul);
  assert_norm (classify opaque_read = 1ul);
  assert_norm (classify opaque_different = 2ul);
  assert_norm (classify (opaque_request unknown2) = 3ul);
  assert_norm (classify (opaque_request map_read2) = 13ul);
  assert_norm (classify (opaque_request choice_read2) = 5ul)
let lemma_opaque_stores () : Lemma True =
  assert_norm (classify (opaque_request write2) = 6ul);
  assert_norm (classify opaque_ordered = 15ul);
  assert_norm (classify (opaque_request overwritten2) = 16ul);
  assert_norm (classify (opaque_request back_write2) = 8ul);
  assert_norm (classify (opaque_request (lift mapped)) = 9ul)
let lemma_opaque_links () : Lemma True =
  assert_norm (classify { opaque_read with j = second } = 0ul);
  assert_norm (classify { opaque_read with a = { opaque_read.a with domain2_kind = 2ul } } = 0ul);
  assert_norm (classify { opaque_read with a = { opaque_read.a with domain2 = 999ul } } = 0ul);
  assert_norm (classify { opaque_read with source = { opaque_read.source with arg2 = 99ul } } = 0ul)
let opaque_private = { (opaque_request unknown2) with private_store = true }
let opaque_no_expand = { (opaque_request unknown2) with expand_store = false }
let opaque_no_order = { opaque_ordered with index_before = false }
let opaque_no_sort = { opaque_ordered with sort_store = false }
let lemma_opaque_private () : Lemma True =
  assert_norm (classify opaque_private = 0ul)
let lemma_opaque_no_expand () : Lemma True =
  assert_norm (classify opaque_no_expand = 0ul)
let lemma_opaque_no_order () : Lemma True =
  assert_norm (classify opaque_no_order = 0ul)
let lemma_opaque_no_sort () : Lemma True =
  assert_norm (classify opaque_no_sort = 0ul)

let carrier_node (n:node) =
  if n.kind = 2ul then { n with domain = 400ul; domain_kind = 3ul } else n
let carrier_request (p:request) : request = {
  p with source = carrier_node p.source; a = carrier_node p.a;
    i = carrier_node p.i; v = carrier_node p.v;
    base = carrier_node p.base; si = carrier_node p.si; sv = carrier_node p.sv;
    other0 = carrier_node p.other0; other1 = carrier_node p.other1;
    deep0 = carrier_node p.deep0; deep1 = carrier_node p.deep1; deep2 = carrier_node p.deep2;
}
let carrier_function = {
  (carrier_request function_read) with i = opaque_index index_node;
    a = { (carrier_node function_read.a) with function_domain = 400ul };
}
let carrier_double_not = carrier_request double_not
let carrier_absorption = carrier_request absorption
let carrier_absorption_right = {
  carrier_absorption with i = { carrier_absorption.i with arg0 = 3ul; arg1 = 1ul };
    other0 = carrier_node (bool_array 3ul); other1 = carrier_node (bool_array 1ul);
}
let carrier_contradiction = carrier_request contradiction
let carrier_nested = carrier_request negated_nested
let carrier_nested_right = {
  carrier_nested with other0 = { carrier_nested.other0 with arg0 = 3ul; arg1 = 1ul };
    deep0 = carrier_node (bool_array 3ul); deep1 = carrier_node (bool_array 1ul);
}
let carrier_union = carrier_request union
let carrier_difference = carrier_request difference
let carrier_subset = carrier_request subset
let lemma_carrier_function () : Lemma True =
  assert_norm (classify carrier_function = 14ul)
let lemma_carrier_maps () : Lemma True =
  assert_norm (classify carrier_double_not = 17ul);
  assert_norm (classify carrier_absorption = 18ul);
  assert_norm (classify carrier_absorption_right = 18ul);
  assert_norm (classify carrier_contradiction = 19ul)
let lemma_carrier_nested () : Lemma True =
  assert_norm (classify carrier_nested = 20ul);
  assert_norm (classify carrier_nested_right = 20ul)
let lemma_carrier_sets () : Lemma True =
  assert_norm (classify carrier_union = 21ul);
  assert_norm (classify carrier_difference = 22ul);
  assert_norm (classify carrier_subset = 23ul)
let carrier_bad_domain = {
  carrier_double_not with a = { carrier_double_not.a with domain = 999ul };
}
let carrier_bad_kind = {
  carrier_double_not with a = { carrier_double_not.a with domain_kind = 2ul };
}
let carrier_bad_function = {
  carrier_function with a = { carrier_function.a with function_domain = 999ul };
}
let carrier_two_indices = {
  carrier_double_not with source = two carrier_double_not.source;
    a = two carrier_double_not.a; base = two carrier_double_not.base;
}
let carrier_store_equality = {
  (carrier_request eq) with si = opaque_index eq.si;
}
let lemma_carrier_bad_domain () : Lemma True =
  assert_norm (classify carrier_bad_domain = 0ul)
let lemma_carrier_bad_kind () : Lemma True =
  assert_norm (classify carrier_bad_kind = 0ul)
let lemma_carrier_bad_function () : Lemma True =
  assert_norm (classify carrier_bad_function = 0ul)
let lemma_carrier_two_indices () : Lemma True =
  assert_norm (classify carrier_two_indices = 17ul)
let lemma_carrier_store_equality () : Lemma True =
  assert_norm (classify carrier_store_equality = 11ul)

let paired_store_equality = { (lift eq) with a = read2.a }
let lemma_paired_store_equality () : Lemma True =
  assert_norm (classify paired_store_equality = 11ul);
  assert_norm (classify (opaque_request paired_store_equality) = 11ul);
  assert_norm (classify {
    (carrier_request (opaque_request paired_store_equality)) with
      si = opaque_index paired_store_equality.si;
  } = 11ul)
let lemma_store_equality_guards () : Lemma True =
  assert_norm (classify { carrier_store_equality with
    si = { carrier_store_equality.si with sort = 999ul } } = 0ul);
  assert_norm (classify { paired_store_equality with
    sj = { second with sort = 999ul } } = 0ul);
  assert_norm (classify { paired_store_equality with
    a = { paired_store_equality.a with arg2 = 99ul } } = 0ul);
  assert_norm (classify { paired_store_equality with
    a = { paired_store_equality.a with domain2 = 999ul } } = 0ul);
  assert_norm (classify { paired_store_equality with
    base = { paired_store_equality.base with id = 99ul } } = 0ul);
  assert_norm (classify { paired_store_equality with
    a = { paired_store_equality.a with parameters = 1ul } } = 0ul);
  assert_norm (classify { paired_store_equality with
    a = { paired_store_equality.a with dims = 3ul } } = 0ul)

let paired_absorption = lift carrier_absorption
let or_absorption = {
  absorption with source = { absorption.source with function_op = 3ul; function_domain2 = 300ul };
    i = { absorption.i with function_op = 3ul; function_domain2 = 300ul };
}
let or_absorption_right = {
  or_absorption with i = { or_absorption.i with arg0 = 3ul; arg1 = 1ul };
    other0 = bool_array 3ul; other1 = bool_array 1ul;
}
let or_complement = {
  contradiction with source = { contradiction.source with function_op = 3ul; function_domain2 = 300ul };
}
let lemma_or_positive () : Lemma True =
  assert_norm (classify or_absorption = 24ul);
  assert_norm (classify or_absorption_right = 24ul);
  assert_norm (classify or_complement = 25ul)
let lemma_or_carrier () : Lemma True =
  assert_norm (classify (carrier_request or_absorption) = 24ul);
  assert_norm (classify (carrier_request or_complement) = 25ul);
  assert_norm (classify (lift (carrier_request or_absorption_right)) = 24ul);
  assert_norm (classify (opaque_request (lift or_complement)) = 25ul)
let lemma_or_function_guards () : Lemma True =
  assert_norm (classify { or_absorption with source = { or_absorption.source with function_op = 0ul } } = 0ul);
  assert_norm (classify { or_absorption with i = { or_absorption.i with function_op = 2ul } } = 0ul);
  assert_norm (classify { or_absorption with source = { or_absorption.source with function_domain2 = 999ul } } = 0ul);
  assert_norm (classify { or_absorption with i = { or_absorption.i with function_domain2 = 999ul } } = 0ul)
let lemma_or_link_guards () : Lemma True =
  assert_norm (classify { or_absorption with i = { or_absorption.i with arg0 = 99ul } } = 0ul);
  assert_norm (classify { or_complement with i = { or_complement.i with arg0 = 99ul } } = 0ul);
  assert_norm (classify { or_complement with i = { or_complement.i with function_op = 0ul } } = 0ul)
let lemma_or_shape_guards () : Lemma True =
  assert_norm (classify { or_absorption with source = { or_absorption.source with arity = 3ul } } = 0ul);
  assert_norm (classify { or_absorption with i = { or_absorption.i with parameters = 0ul } } = 0ul);
  assert_norm (classify { or_complement with source = { or_complement.source with dims = 3ul } } = 0ul);
  assert_norm (classify { (lift or_complement) with
    i = { (two or_complement.i) with domain2 = 999ul } } = 0ul)
let paired_absorption_right = lift carrier_absorption_right
let idempotent (op:U.t) = {
  or_absorption with source = { or_absorption.source with function_op = op; arg1 = or_absorption.a.id };
    i = or_absorption.a;
}
let lemma_idempotent_positive () : Lemma True =
  assert_norm (classify (idempotent 2ul) = 26ul);
  assert_norm (classify (idempotent 3ul) = 26ul)
let lemma_idempotent_carriers () : Lemma True =
  assert_norm (classify (carrier_request (idempotent 2ul)) = 26ul);
  assert_norm (classify (lift (carrier_request (idempotent 3ul))) = 26ul);
  assert_norm (classify (opaque_request (lift (idempotent 2ul))) = 26ul)
let idempotent_and = idempotent 2ul
let idempotent_or = idempotent 3ul
let lemma_idempotent_function_guards () : Lemma True =
  assert_norm (classify (idempotent 0ul) = 0ul);
  assert_norm (classify { idempotent_and with source = { idempotent_and.source with function_domain2 = 999ul } } = 0ul);
  assert_norm (classify { idempotent_and with source = { idempotent_and.source with function_range = 999ul } } = 0ul);
  assert_norm (classify { idempotent_and with source = { idempotent_and.source with parameters = 0ul } } = 0ul)
let lemma_idempotent_link_guards () : Lemma True =
  assert_norm (classify { idempotent_or with source = { idempotent_or.source with arg0 = 999ul } } = 0ul);
  assert_norm (classify { idempotent_or with source = { idempotent_or.source with arg1 = 999ul } } = 0ul);
  assert_norm (classify { idempotent_or with i = { idempotent_or.i with id = 999ul } } = 0ul);
  assert_norm (classify { idempotent_or with i = { idempotent_or.i with sort = 999ul } } = 0ul)
let lemma_idempotent_arity_guards () : Lemma True =
  assert_norm (classify { idempotent_and with source = { idempotent_and.source with arity = 3ul } } = 0ul);
  assert_norm (classify { idempotent_and with source = { idempotent_and.source with function_arity = 3ul } } = 0ul);
  assert_norm (classify { idempotent_and with source = { idempotent_and.source with dims = 3ul } } = 0ul)
let paired_contradiction = lift carrier_contradiction
let commuted_nested = {
  negated_nested with source = { negated_nested.source with arg0 = 2ul; arg1 = 1ul;
      function_domain2 = 300ul };
    a = negated_nested.i; i = negated_nested.a;
    base = { negated_nested.other0 with function_domain2 = 300ul };
    si = negated_nested.deep0; sv = negated_nested.deep1;
}
let commuted_nested_right = {
  commuted_nested with base = { commuted_nested.base with arg0 = 3ul; arg1 = 1ul };
    si = bool_array 3ul; sv = bool_array 1ul;
}
let lemma_commuted_nested_positive () : Lemma True =
  assert_norm (classify commuted_nested = 27ul);
  assert_norm (classify commuted_nested_right = 27ul);
  assert_norm (classify (carrier_request commuted_nested) = 27ul);
  assert_norm (classify (opaque_request (lift commuted_nested_right)) = 27ul)
let lemma_commuted_nested_function_guards () : Lemma True =
  assert_norm (classify { commuted_nested with source = { commuted_nested.source with function_op = 0ul } } = 0ul);
  assert_norm (classify { commuted_nested with a = { commuted_nested.a with function_op = 0ul } } = 0ul);
  assert_norm (classify { commuted_nested with base = { commuted_nested.base with function_op = 3ul } } = 0ul);
  assert_norm (classify { commuted_nested with base = { commuted_nested.base with function_domain2 = 999ul } } = 0ul)
let lemma_commuted_nested_link_guards () : Lemma True =
  assert_norm (classify { commuted_nested with source = { commuted_nested.source with arg0 = 999ul } } = 0ul);
  assert_norm (classify { commuted_nested with a = { commuted_nested.a with arg0 = 999ul } } = 0ul);
  assert_norm (classify { commuted_nested with base = { commuted_nested.base with arg1 = 999ul } } = 0ul);
  assert_norm (classify { commuted_nested with
    source = { commuted_nested.source with arg1 = 999ul }; i = bool_array 999ul } = 0ul)
let lemma_commuted_nested_shape_guards () : Lemma True =
  assert_norm (classify { commuted_nested with source = { commuted_nested.source with function_domain2 = 999ul } } = 0ul);
  assert_norm (classify { commuted_nested with sv = { commuted_nested.sv with sort = 999ul } } = 0ul);
  assert_norm (classify { commuted_nested with a = { commuted_nested.a with arity = 2ul } } = 0ul);
  assert_norm (classify { commuted_nested with base = { commuted_nested.base with parameters = 0ul } } = 0ul)
let commuted_duplicate (op:U.t) = {
  or_absorption with
    source = { or_absorption.source with function_op = op; arg0 = or_absorption.i.id; arg1 = or_absorption.a.id };
    a = { or_absorption.i with function_op = op }; i = or_absorption.a;
    base = or_absorption.other0; si = or_absorption.other1;
}
let commuted_duplicate_and = commuted_duplicate 2ul
let commuted_duplicate_or = commuted_duplicate 3ul
let commuted_duplicate_right = {
  commuted_duplicate_and with a = { commuted_duplicate_and.a with arg0 = 3ul; arg1 = 1ul };
    base = bool_array 3ul; si = bool_array 1ul;
}
let lemma_commuted_duplicate_positive () : Lemma True =
  assert_norm (classify commuted_duplicate_and = 28ul);
  assert_norm (classify commuted_duplicate_or = 28ul);
  assert_norm (classify commuted_duplicate_right = 28ul);
  assert_norm (classify (carrier_request commuted_duplicate_or) = 28ul);
  assert_norm (classify (opaque_request (lift commuted_duplicate_right)) = 28ul)
let lemma_commuted_duplicate_function_guards () : Lemma True =
  assert_norm (classify { commuted_duplicate_and with source = { commuted_duplicate_and.source with function_op = 0ul } } = 0ul);
  assert_norm (classify { commuted_duplicate_and with a = { commuted_duplicate_and.a with function_op = 3ul } } = 0ul);
  assert_norm (classify { commuted_duplicate_or with a = { commuted_duplicate_or.a with function_domain2 = 999ul } } = 0ul);
  assert_norm (classify { commuted_duplicate_or with source = { commuted_duplicate_or.source with function_domain2 = 999ul } } = 0ul)
let lemma_commuted_duplicate_link_guards () : Lemma True =
  assert_norm (classify { commuted_duplicate_and with source = { commuted_duplicate_and.source with arg0 = 999ul } } = 0ul);
  assert_norm (classify { commuted_duplicate_and with a = { commuted_duplicate_and.a with arg1 = 999ul } } = 0ul);
  assert_norm (classify { commuted_duplicate_or with base = { commuted_duplicate_or.base with id = 999ul } } = 0ul);
  assert_norm (classify { commuted_duplicate_or with source = { commuted_duplicate_or.source with arg1 = 999ul };
    i = bool_array 999ul } = 0ul)
let lemma_commuted_duplicate_shape_guards () : Lemma True =
  assert_norm (classify { commuted_duplicate_and with a = { commuted_duplicate_and.a with arity = 3ul } } = 0ul);
  assert_norm (classify { commuted_duplicate_or with a = { commuted_duplicate_or.a with parameters = 0ul } } = 0ul);
  assert_norm (classify { commuted_duplicate_or with si = { commuted_duplicate_or.si with sort = 999ul } } = 0ul);
  assert_norm (classify { commuted_duplicate_and with source = { commuted_duplicate_and.source with dims = 3ul } } = 0ul)
let paired_nested = lift carrier_nested
let paired_nested_right = lift carrier_nested_right
let paired_union = lift carrier_union
let paired_difference = lift carrier_difference
let paired_subset = lift carrier_subset
let lemma_paired_maps () : Lemma True =
  assert_norm (classify paired_absorption = 18ul);
  assert_norm (classify paired_absorption_right = 18ul);
  assert_norm (classify paired_contradiction = 19ul)
let lemma_paired_nested () : Lemma True =
  assert_norm (classify paired_nested = 20ul);
  assert_norm (classify paired_nested_right = 20ul)
let lemma_paired_sets () : Lemma True =
  assert_norm (classify paired_union = 21ul);
  assert_norm (classify paired_difference = 22ul);
  assert_norm (classify paired_subset = 23ul)
let paired_bad_domain = {
  paired_absorption with other1 = { paired_absorption.other1 with domain2 = 999ul };
}
let paired_bad_kind = {
  carrier_two_indices with source = { carrier_two_indices.source with domain2_kind = 2ul };
    a = { carrier_two_indices.a with domain2_kind = 2ul };
    base = { carrier_two_indices.base with domain2_kind = 2ul };
}
let paired_bad_operator = {
  carrier_two_indices with a = { carrier_two_indices.a with function_op = 0ul };
}
let paired_three_indices = {
  carrier_two_indices with source = { carrier_two_indices.source with dims = 3ul };
    a = { carrier_two_indices.a with dims = 3ul };
    base = { carrier_two_indices.base with dims = 3ul };
}
let lemma_paired_bad_domain () : Lemma True =
  assert_norm (classify paired_bad_domain = 0ul)
let lemma_paired_bad_kind () : Lemma True =
  assert_norm (classify paired_bad_kind = 0ul)
let lemma_paired_bad_operator () : Lemma True =
  assert_norm (classify paired_bad_operator = 0ul)
let lemma_paired_three_indices () : Lemma True =
  assert_norm (classify paired_three_indices = 0ul)

let index_sort (kind:U.t) =
  if kind = 0ul then 100ul else if kind = 1ul then 101ul else 400ul
let binary_function (first_kind second_kind result_kind:U.t) : request =
  let first = index_sort first_kind in
  let second = index_sort second_kind in
  let result = if result_kind = 0ul then 500ul else 300ul in
  { read2 with
    source = { read2.source with sort = result; kind = result_kind };
    a = { read2.a with op = 12ul; arity = 0ul; parameters = 1ul;
      domain = first; domain_kind = first_kind;
      domain2 = second; domain2_kind = second_kind;
      range = result; range_kind = result_kind;
      function_arity = 2ul; function_domain = first; function_domain2 = second;
      function_range = result };
    i = { read2.i with sort = first; kind = first_kind };
    j = { read2.j with sort = second; kind = second_kind };
  }
let binary_signatures (first:U.t) =
  [binary_function first 0ul 0ul; binary_function first 0ul 3ul;
   binary_function first 1ul 0ul; binary_function first 1ul 3ul;
   binary_function first 3ul 0ul; binary_function first 3ul 3ul]
let lemma_binary_boolean_domain () : Lemma True =
  assert_norm (FStar.List.Tot.for_all (fun p -> classify p = 14ul) (binary_signatures 0ul))
let lemma_binary_integer_domain () : Lemma True =
  assert_norm (FStar.List.Tot.for_all (fun p -> classify p = 14ul) (binary_signatures 1ul))
let lemma_binary_opaque_domain () : Lemma True =
  assert_norm (FStar.List.Tot.for_all (fun p -> classify p = 14ul) (binary_signatures 3ul))
let binary_read = binary_function 1ul 3ul 3ul
let lemma_binary_function_domains () : Lemma True =
  assert_norm (classify { binary_read with a = { binary_read.a with function_domain = 999ul } } = 0ul);
  assert_norm (classify { binary_read with a = { binary_read.a with function_domain2 = 999ul } } = 0ul);
  assert_norm (classify { binary_read with a = { binary_read.a with function_range = 999ul } } = 0ul)
let lemma_binary_function_shape () : Lemma True =
  assert_norm (classify { binary_read with a = { binary_read.a with function_arity = 1ul } } = 0ul);
  assert_norm (classify { binary_read with a = { binary_read.a with function_arity = 3ul } } = 0ul);
  assert_norm (classify { binary_read with a = { binary_read.a with parameters = 0ul } } = 0ul);
  assert_norm (classify { binary_read with a = { binary_read.a with arity = 1ul } } = 0ul)
let lemma_binary_select_links () : Lemma True =
  assert_norm (classify { binary_read with i = { binary_read.i with sort = 999ul } } = 0ul);
  assert_norm (classify { binary_read with j = { binary_read.j with sort = 999ul } } = 0ul);
  assert_norm (classify { binary_read with source = { binary_read.source with arg2 = 99ul } } = 0ul);
  assert_norm (classify { binary_read with source = { binary_read.source with arity = 2ul } } = 0ul)
let lemma_binary_dimension_guards () : Lemma True =
  assert_norm (classify { binary_read with a = { binary_read.a with dims = 3ul; function_arity = 3ul } } = 0ul);
  assert_norm (classify { binary_read with a = { binary_read.a with domain2_kind = 2ul } } = 0ul);
  assert_norm (classify { function_read with a = { function_read.a with function_domain2 = 999ul } } = 14ul)

let binary_map_read (first_kind second_kind result_kind:U.t) : request =
  let p = binary_function first_kind second_kind result_kind in
  { p with
    a = { p.a with op = 4ul; arity = 2ul; arg0 = 30ul; arg1 = 31ul;
      function_domain = 601ul; function_domain2 = 602ul };
    base = { p.a with id = 30ul; op = 0ul; arity = 0ul; parameters = 0ul;
      sort = 701ul; range = 601ul; range_kind = 3ul };
    si = { p.a with id = 31ul; op = 0ul; arity = 0ul; parameters = 0ul;
      sort = 702ul; range = 602ul; range_kind = 3ul };
  }
let binary_map_signatures (first:U.t) =
  [binary_map_read first 0ul 0ul; binary_map_read first 0ul 3ul;
   binary_map_read first 1ul 0ul; binary_map_read first 1ul 3ul;
   binary_map_read first 3ul 0ul; binary_map_read first 3ul 3ul]
let lemma_binary_map_boolean_indices () : Lemma True =
  assert_norm (FStar.List.Tot.for_all (fun p -> classify p = 13ul) (binary_map_signatures 0ul))
let lemma_binary_map_integer_indices () : Lemma True =
  assert_norm (FStar.List.Tot.for_all (fun p -> classify p = 13ul) (binary_map_signatures 1ul))
let lemma_binary_map_opaque_indices () : Lemma True =
  assert_norm (FStar.List.Tot.for_all (fun p -> classify p = 13ul) (binary_map_signatures 3ul))
let mapped_read2 = binary_map_read 1ul 3ul 3ul
let lemma_binary_map_function_links () : Lemma True =
  assert_norm (classify { mapped_read2 with a = { mapped_read2.a with function_domain = 999ul } } = 0ul);
  assert_norm (classify { mapped_read2 with a = { mapped_read2.a with function_domain2 = 999ul } } = 0ul);
  assert_norm (classify { mapped_read2 with a = { mapped_read2.a with function_range = 999ul } } = 0ul);
  assert_norm (classify { mapped_read2 with a = { mapped_read2.a with function_arity = 1ul } } = 0ul);
  assert_norm (classify { mapped_read2 with a = { mapped_read2.a with function_arity = 3ul } } = 0ul)
let lemma_binary_map_operand_links () : Lemma True =
  assert_norm (classify { mapped_read2 with a = { mapped_read2.a with arg0 = 99ul } } = 0ul);
  assert_norm (classify { mapped_read2 with a = { mapped_read2.a with arg1 = 99ul } } = 0ul);
  assert_norm (classify { mapped_read2 with base = { mapped_read2.base with range = 999ul } } = 0ul);
  assert_norm (classify { mapped_read2 with si = { mapped_read2.si with range = 999ul } } = 0ul);
  assert_norm (classify { mapped_read2 with si = { mapped_read2.si with kind = 3ul } } = 0ul)
let lemma_binary_map_index_links () : Lemma True =
  assert_norm (classify { mapped_read2 with si = { mapped_read2.si with domain = 999ul } } = 0ul);
  assert_norm (classify { mapped_read2 with si = { mapped_read2.si with domain2 = 999ul } } = 0ul);
  assert_norm (classify { mapped_read2 with si = { mapped_read2.si with dims = 1ul } } = 0ul);
  assert_norm (classify { mapped_read2 with source = { mapped_read2.source with arg2 = 99ul } } = 0ul);
  assert_norm (classify { mapped_read2 with j = { mapped_read2.j with sort = 999ul } } = 0ul)
let lemma_binary_map_shape_guards () : Lemma True =
  assert_norm (classify { mapped_read2 with a = { mapped_read2.a with arity = 3ul; function_arity = 3ul } } = 0ul);
  assert_norm (classify { mapped_read2 with a = { mapped_read2.a with parameters = 0ul } } = 0ul);
  assert_norm (classify { mapped_read2 with a = { mapped_read2.a with dims = 3ul } } = 0ul);
  assert_norm (classify { map_read with a = { map_read.a with function_domain2 = 999ul } } = 13ul)

let binary_constant_map (first_kind second_kind result_kind:U.t) : request =
  let p = binary_map_read first_kind second_kind result_kind in
  { p with
    source = { p.a with id = 2ul };
    a = { p.base with op = 3ul; arity = 1ul; parameters = 1ul; arg0 = 40ul };
    i = { p.si with op = 3ul; arity = 1ul; parameters = 1ul; arg0 = 41ul };
    base = { value_node with id = 40ul; sort = 601ul };
    other0 = { value_node with id = 41ul; sort = 602ul };
  }
let binary_constant_map_signatures (first:U.t) =
  [binary_constant_map first 0ul 0ul; binary_constant_map first 0ul 3ul;
   binary_constant_map first 1ul 0ul; binary_constant_map first 1ul 3ul;
   binary_constant_map first 3ul 0ul; binary_constant_map first 3ul 3ul]
let lemma_binary_constant_map_boolean_indices () : Lemma True =
  assert_norm (FStar.List.Tot.for_all (fun p -> classify p = 9ul) (binary_constant_map_signatures 0ul))
let lemma_binary_constant_map_integer_indices () : Lemma True =
  assert_norm (FStar.List.Tot.for_all (fun p -> classify p = 9ul) (binary_constant_map_signatures 1ul))
let lemma_binary_constant_map_opaque_indices () : Lemma True =
  assert_norm (FStar.List.Tot.for_all (fun p -> classify p = 9ul) (binary_constant_map_signatures 3ul))
let constant_map2 = binary_constant_map 1ul 3ul 3ul
let lemma_binary_constant_map_functions () : Lemma True =
  assert_norm (classify { constant_map2 with source = { constant_map2.source with function_domain = 999ul } } = 0ul);
  assert_norm (classify { constant_map2 with source = { constant_map2.source with function_domain2 = 999ul } } = 0ul);
  assert_norm (classify { constant_map2 with source = { constant_map2.source with function_range = 999ul } } = 0ul);
  assert_norm (classify { constant_map2 with source = { constant_map2.source with function_arity = 1ul } } = 0ul)
let lemma_binary_constant_map_operands () : Lemma True =
  assert_norm (classify { constant_map2 with source = { constant_map2.source with arg0 = 99ul } } = 0ul);
  assert_norm (classify { constant_map2 with source = { constant_map2.source with arg1 = 99ul } } = 0ul);
  assert_norm (classify { constant_map2 with a = { constant_map2.a with arg0 = 99ul } } = 0ul);
  assert_norm (classify { constant_map2 with i = { constant_map2.i with arg0 = 99ul } } = 0ul)
let lemma_binary_constant_map_domains () : Lemma True =
  assert_norm (classify { constant_map2 with i = { constant_map2.i with domain = 999ul } } = 0ul);
  assert_norm (classify { constant_map2 with i = { constant_map2.i with domain2 = 999ul } } = 0ul);
  assert_norm (classify { constant_map2 with i = { constant_map2.i with dims = 1ul } } = 0ul);
  assert_norm (classify { constant_map2 with other0 = { constant_map2.other0 with sort = 999ul } } = 0ul)
let lemma_binary_constant_map_shapes () : Lemma True =
  assert_norm (classify { constant_map2 with i = { constant_map2.i with op = 0ul } } = 0ul);
  assert_norm (classify { constant_map2 with i = { constant_map2.i with parameters = 0ul } } = 0ul);
  assert_norm (classify { constant_map2 with source = { constant_map2.source with parameters = 0ul } } = 0ul);
  assert_norm (classify { constant_map2 with source = { constant_map2.source with arity = 3ul; function_arity = 3ul } } = 0ul);
  assert_norm (classify { constant_map2 with source = { constant_map2.source with dims = 3ul } } = 0ul);
  assert_norm (classify { mapped with source = { mapped.source with function_domain2 = 999ul } } = 9ul)
