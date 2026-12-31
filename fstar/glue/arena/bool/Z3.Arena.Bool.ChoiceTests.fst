module Z3.Arena.Bool.ChoiceTests

open Z3.Arena.Bool.Choice
module B = Z3.Arena.Pb.Rewriter

let node (id kind op arity:FStar.UInt32.t) : node =
  {id=id; sort=kind; kind=kind; op=op; arity=arity; parameters=0ul;
   arg0=10ul; arg1=11ul; arg2=12ul; input_kind=1ul;
   literal=false; magnitude=0ul; negative=false}
let program () : B.packet =
  let n : B.node = {op=0ul; left=0ul; right=0ul; magnitude=0ul; negative=false; depth=0ul} in
  {n0=n; n1=n; n2=n; n3=n; n4=n; n5=n; n6=n; n7=n;
   n8=n; n9=n; n10=n; n11=n; n12=n; n13=n; n14=n; n15=n;
   n16=n; n17=n; n18=n; n19=n; n20=n; n21=n; n22=n; n23=n;
   n24=n; n25=n; n26=n; n27=n; n28=n; n29=n; n30=n; n31=n;
   source=0ul; target=0ul}
let equality () : packet =
  let root = { (node 20ul 0ul 2ul 2ul) with arg1=10ul } in
  let leaf = node 10ul 1ul 0ul 0ul in
  let blank = program () in
  {source=root; target=node 21ul 0ul 4ul 0ul; left=leaf; right=leaf; inner=leaf;
   first=blank; second=blank; third=blank; fourth=blank;
   leaf0=10ul; leaf1=11ul; leaf2=12ul; leaf3=13ul}
let reflexive () : Lemma (check (equality ())) = assert_norm (check (equality ()))
let false_reflexive_refused () : Lemma (
    not (check ({(equality ()) with target=node 21ul 0ul 5ul 0ul}))) =
  assert_norm (not (check ({(equality ()) with target=node 21ul 0ul 5ul 0ul})))
let parameters_refused () : Lemma (
    not (check ({(equality ()) with source={ (equality ()).source with parameters=1ul }}))) =
  assert_norm (not (check ({(equality ()) with source={ (equality ()).source with parameters=1ul }})))
let wrong_binding_refused () : Lemma (
    not (check ({(equality ()) with left=node 99ul 1ul 0ul 0ul}))) =
  assert_norm (not (check ({(equality ()) with left=node 99ul 1ul 0ul 0ul})))
let numeric () : packet =
  { (equality ()) with source=node 20ul 0ul 2ul 2ul;
    left={ (node 10ul 1ul 0ul 0ul) with literal=true; magnitude=1ul };
    right={ (node 11ul 1ul 0ul 0ul) with literal=true; magnitude=2ul };
    target=node 21ul 0ul 5ul 0ul }
let unequal_literals () : Lemma (check (numeric ())) = assert_norm (check (numeric ()))
let unequal_literals_true_refused () : Lemma (
    not (check ({(numeric ()) with target=node 21ul 0ul 4ul 0ul}))) =
  assert_norm (not (check ({(numeric ()) with target=node 21ul 0ul 4ul 0ul})))
let zero_sign () : packet =
  { (numeric ()) with target=node 21ul 0ul 4ul 0ul;
    left={ (numeric ()).left with magnitude=0ul; negative=true };
    right={ (numeric ()).right with magnitude=0ul } }
let signed_zero () : Lemma (check (zero_sign ())) = assert_norm (check (zero_sign ()))
let duplicated () : packet =
  { (equality ()) with source={ (node 20ul 0ul 3ul 3ul) with arg2=10ul };
    target=node 21ul 0ul 5ul 0ul }
let duplicate_distinct () : Lemma (check (duplicated ())) = assert_norm (check (duplicated ()))
let nonduplicate_refused () : Lemma (
    not (check ({(duplicated ()) with source=node 20ul 0ul 3ul 3ul}))) =
  assert_norm (not (check ({(duplicated ()) with source=node 20ul 0ul 3ul 3ul})))
let boolean_distinct () : packet =
  { (duplicated ()) with source={ (node 20ul 0ul 3ul 3ul) with input_kind=0ul } }
let bool_distinct () : Lemma (check (boolean_distinct ())) =
  assert_norm (check (boolean_distinct ()))
let binary () : packet =
  { (numeric ()) with source=node 20ul 0ul 3ul 2ul;
    target={ (node 21ul 0ul 6ul 1ul) with arg0=22ul };
    inner={ (node 22ul 0ul 2ul 2ul) with arg0=11ul; arg1=10ul } }
let binary_distinct () : Lemma (check (binary ())) = assert_norm (check (binary ()))
let binary_wrong_inner_refused () : Lemma (
    not (check ({(binary ()) with inner=node 99ul 0ul 2ul 2ul}))) =
  assert_norm (not (check ({(binary ()) with inner=node 99ul 0ul 2ul 2ul})))
let ite () : packet =
  { (equality ()) with source=node 20ul 1ul 1ul 3ul; target=node 21ul 1ul 0ul 0ul }
let ite_equal_selectors () : Lemma (check (ite ())) = assert_norm (check (ite ()))
let ite_wrong_range_refused () : Lemma (
    not (check ({(ite ()) with target=node 21ul 0ul 0ul 0ul}))) =
  assert_norm (not (check ({(ite ()) with target=node 21ul 0ul 0ul 0ul})))
let wrong_program () : B.packet =
  { (program ()) with n1={ (program ()).n1 with op=1ul }; target=1ul }
let ite_changed_selector_refused () : Lemma (
    not (check ({(ite ()) with second=wrong_program ()}))) =
  assert_norm (not (check ({(ite ()) with second=wrong_program ()})))
let scalar_ite () : packet =
  { (ite ()) with source=node 20ul 2ul 1ul 3ul; target=node 21ul 2ul 0ul 0ul }
let scalar_selectors () : Lemma (check (scalar_ite ())) =
  assert_norm (check (scalar_ite ()))
let scalar_wrong_range_refused () : Lemma (
    not (check ({(scalar_ite ()) with target=node 21ul 1ul 0ul 0ul}))) =
  assert_norm (not (check ({(scalar_ite ()) with target=node 21ul 1ul 0ul 0ul})))
let scalar_changed_selector_refused () : Lemma (
    not (check ({(scalar_ite ()) with third=wrong_program ()}))) =
  assert_norm (not (check ({(scalar_ite ()) with third=wrong_program ()})))
let unknown_kind_refused () : Lemma (
    not (check ({(scalar_ite ()) with source=node 20ul 3ul 1ul 3ul;
                                       target=node 21ul 3ul 0ul 0ul}))) =
  assert_norm (not (check ({(scalar_ite ()) with source=node 20ul 3ul 1ul 3ul;
                                              target=node 21ul 3ul 0ul 0ul})))
