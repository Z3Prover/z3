module Z3.Arena.Datatype.RewriterTests

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Arena.Datatype.Rewriter

let leaf : node = {
  id=1ul; op=0ul; sort=100ul; kind=1ul; decl=200ul; arity=0ul;
  arg0=10ul; arg1=11ul; constructor=200ul; constructor_arity=2ul;
  accessor=500ul; field=0ul; field_sort=600ul; domain=100ul;
  count=2ul; sole=200ul; selected=10ul; signature=true;
}
let field_value = { leaf with id=10ul; sort=600ul; kind=2ul; count=0ul }
let ctor = { leaf with op=5ul; arity=2ul }
let rec_source = { leaf with id=2ul; op=2ul; sort=300ul; kind=0ul; decl=400ul;
                            arity=1ul; arg0=1ul }
let rec_case : request = {
  source=rec_source; a=ctor; r={ ctor with id=3ul }; base={ leaf with id=3ul };
  v=field_value; selected=field_value;
}
let updated_case = {
  rec_case with a={ leaf with op=4ul; arity=2ul; arg0=3ul; arg1=10ul };
}
let access_case = {
  rec_case with source={ rec_source with op=3ul; sort=600ul; kind=2ul; decl=500ul };
}
let single_access = {
  updated_case with source=access_case.source; a={ updated_case.a with count=1ul };
}
let write_case = {
  rec_case with source={ leaf with id=2ul; op=4ul; arity=2ul; arg0=1ul; arg1=10ul };
}
let eq_case = {
  rec_case with source={ rec_source with op=6ul; arity=2ul; arg1=3ul };
}
let lemma_positive () : Lemma True =
  assert_norm (classify { rec_case with source={ rec_source with op=1ul } } = 1ul);
  assert_norm (classify { rec_case with a={ leaf with count=1ul } } = 2ul);
  assert_norm (classify updated_case = 3ul);
  assert_norm (classify rec_case = 4ul);
  assert_norm (classify { rec_case with source={ rec_source with constructor=201ul } } = 4ul);
  assert_norm (classify access_case = 5ul);
  assert_norm (classify single_access = 6ul);
  assert_norm (classify { single_access with source={ single_access.source with
                   decl=501ul; accessor=501ul; field=1ul; sort=601ul; field_sort=601ul } } = 7ul);
  assert_norm (classify write_case = 8ul);
  assert_norm (classify { write_case with a={ ctor with constructor=201ul; decl=201ul } } = 9ul);
  assert_norm (classify { eq_case with r={ eq_case.r with constructor=201ul; decl=201ul } } = 10ul);
  assert_norm (classify eq_case = 11ul)
let lemma_rejections () : Lemma True =
  assert_norm (classify { rec_case with source={ rec_source with signature=false } } = 0ul);
  assert_norm (classify { rec_case with source={ rec_source with domain=999ul } } = 0ul);
  assert_norm (classify { rec_case with source={ rec_source with arity=2ul } } = 0ul);
  assert_norm (classify { rec_case with a={ ctor with signature=false } } = 0ul);
  assert_norm (classify { rec_case with a=leaf } = 0ul);
  assert_norm (classify { access_case with source={ access_case.source with constructor=201ul } } = 0ul);
  assert_norm (classify { access_case with source={ access_case.source with field=2ul } } = 0ul);
  assert_norm (classify { access_case with selected={ field_value with sort=999ul } } = 0ul);
  assert_norm (classify { access_case with selected={ field_value with id=99ul } } = 0ul);
  assert_norm (classify { single_access with a={ single_access.a with count=2ul } } = 0ul);
  assert_norm (classify { single_access with source={ single_access.source with accessor=501ul } } = 0ul);
  assert_norm (classify { single_access with base={ single_access.base with sort=999ul } } = 0ul);
  assert_norm (classify { write_case with v={ field_value with sort=999ul } } = 0ul);
  assert_norm (classify { eq_case with r={ eq_case.r with sort=999ul } } = 0ul);
  assert_norm (classify { eq_case with r={ eq_case.r with arity=1ul; constructor_arity=1ul } } = 0ul)
let lemma_empty_and_larger_constructors () : Lemma True =
  assert_norm (classify { eq_case with a={ ctor with arity=0ul; constructor_arity=0ul };
                                    r={ eq_case.r with arity=0ul; constructor_arity=0ul } } = 11ul);
  assert_norm (classify { eq_case with a={ ctor with arity=1000ul; constructor_arity=1000ul };
                                    r={ eq_case.r with arity=1000ul; constructor_arity=1000ul } } = 11ul)
