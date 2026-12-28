module Z3.Arena.Pb.RewriterTests

open Z3.Arena.Pb.Rewriter

let leaf (op magnitude:FStar.UInt32.t) : node =
  { op=op; left=0ul; right=0ul; magnitude=magnitude; negative=false; depth=0ul }
let blank () : packet =
  let n = leaf 0ul 0ul in
  { n0=n; n1=n; n2=n; n3=n; n4=n; n5=n; n6=n; n7=n;
    n8=n; n9=n; n10=n; n11=n; n12=n; n13=n; n14=n; n15=n;
    n16=n; n17=n; n18=n; n19=n; n20=n; n21=n; n22=n; n23=n;
    n24=n; n25=n; n26=n; n27=n; n28=n; n29=n; n30=n; n31=n;
    source=0ul; target=0ul }
let signed () : packet =
  { (blank ()) with n0=leaf 2ul 0ul; n1=leaf 9ul 0ul;
    n2={op=10ul; left=1ul; right=0ul; magnitude=2ul; negative=true; depth=1ul};
    n3={op=6ul; left=2ul; right=0ul; magnitude=1ul; negative=true; depth=2ul};
    n4={op=3ul; left=0ul; right=0ul; magnitude=0ul; negative=false; depth=1ul};
    source=3ul; target=4ul }
let signed_exact () : Lemma (check (signed ())) = assert_norm (check (signed ()))
let wrong_bound () : Lemma (
    not (check ({ (signed ()) with n3={op=6ul; left=2ul; right=0ul;
      magnitude=2ul; negative=true; depth=2ul} }))) =
  assert_norm (not (check ({ (signed ()) with n3={op=6ul; left=2ul; right=0ul;
    magnitude=2ul; negative=true; depth=2ul} })))
let overflow_refused () : Lemma (
    not (check ({ (signed ()) with n2={op=10ul; left=1ul; right=0ul;
      magnitude=129ul; negative=true; depth=1ul} }))) =
  assert_norm (not (check ({ (signed ()) with n2={op=10ul; left=1ul; right=0ul;
    magnitude=129ul; negative=true; depth=1ul} })))
let fourth_atom_refused () : Lemma (
    not (check ({ (signed ()) with n0=leaf 2ul 3ul }))) =
  assert_norm (not (check ({ (signed ()) with n0=leaf 2ul 3ul })))
let root_refused () : Lemma (not (check ({ (signed ()) with target=32ul }))) =
  assert_norm (not (check ({ (signed ()) with target=32ul })))
let boolean_sum_refused () : Lemma (not (check ({ (signed ()) with target=2ul }))) =
  assert_norm (not (check ({ (signed ()) with target=2ul })))
let cyclic_refused () : Lemma (
    not (check ({ (signed ()) with n2={op=10ul; left=2ul; right=0ul;
      magnitude=2ul; negative=true; depth=1ul} }))) =
  assert_norm (not (check ({ (signed ()) with n2={op=10ul; left=2ul; right=0ul;
    magnitude=2ul; negative=true; depth=1ul} })))
