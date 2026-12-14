module Z3.Arena.Array.RewriterTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Array.Rewriter
module I = FStar.Int32

let leaf : node = {
  id = 1ul; op = 0ul; sort = 200ul; kind = 2ul; dims = 1ul;
  domain = 100ul; domain_kind = 1ul; range = 300ul; range_kind = 3ul;
  arity = 0ul; parameters = 0ul; arg0 = 0ul; arg1 = 0ul; arg2 = 0ul; last = 0ul;
  number = I.zero; number_valid = false;
  function_id = 0ul; function_arity = 0ul; function_domain = 0ul; function_range = 0ul;
}
let index_node = { leaf with id = 10ul; sort = 100ul; kind = 1ul; dims = 0ul }
let value_node = { leaf with id = 20ul; sort = 300ul; kind = 3ul; dims = 0ul }
let read : request = {
  source = { value_node with id = 2ul; op = 1ul; arity = 2ul; arg0 = 1ul; arg1 = 10ul };
  a = { leaf with op = 2ul; arity = 3ul; arg0 = 3ul; arg1 = 10ul; arg2 = 20ul; last = 20ul };
  i = index_node; v = value_node; base = { leaf with id = 3ul };
  si = index_node; sv = value_node; other0 = leaf; other1 = index_node;
  private_store = false; blast = false; expand_store = true; expand_ite = true;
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
