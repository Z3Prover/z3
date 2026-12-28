module Z3.Arena.FloatingPoint.RewriterTests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Arena.FloatingPoint.Rewriter
module U = FStar.UInt32

let missing : node = {
  id=4294967295ul; sort=0ul; kind=0ul; ebits=0ul; sbits=0ul;
  op=0ul; arity=0ul; parameters=0ul; arg0=0ul; arg1=0ul;
  domain=0ul; domain_kind=0ul; mode=0ul;
}
let fp (id op:U.t) : node =
  {missing with id=id; sort=100ul; kind=1ul; ebits=8ul; sbits=24ul; op=op}
let truth (id:U.t) (value:bool) : node =
  {missing with id=id; sort=200ul; kind=3ul; op=(if value then 8ul else 9ul)}
let rm (id mode:U.t) : node =
  {missing with id=id; sort=300ul; kind=2ul; op=921ul; mode=mode}
let unary (id op:U.t) (a:node) : node =
  {a with id=id; op=op; arity=1ul; arg0=a.id; domain=a.sort; domain_kind=a.kind}
let binary (id op:U.t) (a b:node) : node =
  {a with id=id; op=op; arity=2ul; arg0=a.id; arg1=b.id; domain=a.sort; domain_kind=a.kind;
   kind=(if op=7ul || (U.gte op 907ul && U.lte op 911ul) then 3ul else 1ul);
   sort=(if op=7ul || (U.gte op 907ul && U.lte op 911ul) then 200ul else a.sort)}
let packet (s a b i t:node) : request = {source=s; a=a; b=b; inner=i; target=t}
let x = fp 1ul 0ul
let y = fp 2ul 0ul
let nan = fp 3ul 900ul
let inf = fp 4ul 901ul
let pzero = fp 5ul 903ul
let nzero = fp 6ul 904ul
let yes = truth 7ul true
let no = truth 8ul false
let nx = unary 9ul 905ul x
let ax = unary 10ul 906ul x
let neg_zero = packet (unary 11ul 905ul pzero) pzero missing missing nzero
let abs_zero = packet (unary 11ul 906ul nzero) nzero missing missing pzero
let neg_twice = packet (unary 11ul 905ul nx) nx missing x x
let abs_twice = packet (unary 11ul 906ul ax) ax missing x ax
let literal_eq = packet (binary 11ul 911ul pzero nzero) pzero nzero missing yes
let nan_lt = packet (binary 11ul 907ul nan x) nan x missing no
let nan_eq = packet (binary 11ul 911ul nan x) nan x missing no
let self_lt = packet (binary 11ul 907ul x x) x x missing no
let normal_inf =
  packet {(unary 11ul 915ul inf) with kind=3ul; sort=200ul} inf missing missing no
let smt_zero_eq = packet (binary 11ul 7ul pzero nzero) pzero nzero missing no
let rm_eq = packet (binary 11ul 7ul (rm 12ul 0ul) (rm 13ul 4ul))
                   (rm 12ul 0ul) (rm 13ul 4ul) missing no
let max_nan = packet (binary 11ul 920ul nan x) nan x missing x
let swap_gt = packet (binary 11ul 909ul x y) x y missing (binary 12ul 907ul y x)

let positives () : Lemma (
  classify neg_zero = 1ul /\ classify abs_zero = 2ul /\
  classify neg_twice = 3ul /\ classify abs_twice = 4ul /\
  classify literal_eq = 5ul /\ classify nan_lt = 6ul /\ classify nan_eq = 7ul /\
  classify self_lt = 8ul /\ classify normal_inf = 9ul /\ classify smt_zero_eq = 10ul /\
  classify rm_eq = 11ul /\ classify max_nan = 12ul /\ classify swap_gt = 13ul) =
  assert_norm (classify neg_zero = 1ul);
  assert_norm (classify abs_zero = 2ul);
  assert_norm (classify neg_twice = 3ul);
  assert_norm (classify abs_twice = 4ul);
  assert_norm (classify literal_eq = 5ul);
  assert_norm (classify nan_lt = 6ul);
  assert_norm (classify nan_eq = 7ul);
  assert_norm (classify self_lt = 8ul);
  assert_norm (classify normal_inf = 9ul);
  assert_norm (classify smt_zero_eq = 10ul);
  assert_norm (classify rm_eq = 11ul);
  assert_norm (classify max_nan = 12ul);
  assert_norm (classify swap_gt = 13ul)

let refusals () : Lemma True =
  assert_norm (classify {neg_zero with target=pzero} = 0ul);
  assert_norm (classify {neg_twice with target=y} = 0ul);
  assert_norm (classify {abs_twice with target=x} = 0ul);
  assert_norm (classify {literal_eq with target=no} = 0ul);
  assert_norm (classify {smt_zero_eq with target=yes} = 0ul);
  assert_norm (classify {nan_eq with target=yes} = 0ul);
  assert_norm (classify {neg_twice with source={neg_twice.source with op=0ul}} = 0ul);
  assert_norm (classify {neg_twice with source={neg_twice.source with parameters=1ul}} = 0ul);
  assert_norm (classify {neg_twice with a={nx with id=99ul}} = 0ul);
  assert_norm (classify {nan_lt with b={x with sort=101ul; ebits=11ul; sbits=53ul}} = 0ul);
  assert_norm (classify {rm_eq with b={rm_eq.b with mode=5ul}} = 0ul);
  assert_norm (classify {neg_zero with a={pzero with sbits=129ul}} = 0ul);
  assert_norm (classify (packet (binary 11ul 919ul pzero nzero) pzero nzero missing pzero) = 0ul)
