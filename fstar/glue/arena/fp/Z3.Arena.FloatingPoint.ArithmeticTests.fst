module Z3.Arena.FloatingPoint.ArithmeticTests

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Arena.FloatingPoint.Arithmetic
module U = FStar.UInt32

let missing : node = {
  id=4294967295ul; sort=0ul; kind=0ul; ebits=0ul; sbits=0ul; op=0ul;
  arity=0ul; parameters=0ul; arg0=0ul; arg1=0ul; arg2=0ul; arg3=0ul; mode=0ul;
}
let fp (id op:U.t) : node =
  {missing with id=id; sort=100ul; kind=1ul; ebits=8ul; sbits=24ul; op=op}
let rne = {missing with id=1ul; sort=200ul; kind=2ul; op=921ul}
let nan = fp 2ul 900ul
let pinf = fp 3ul 901ul
let ninf = fp 4ul 902ul
let pzero = fp 5ul 903ul
let nzero = fp 6ul 904ul
let x = fp 7ul 0ul
let y = fp 8ul 0ul
let packet (op:U.t) (a b c target:node) : request = {
  source={(fp 100ul op) with
    arity=(if op=927ul || op=928ul || op=929ul then 2ul else if op=926ul then 4ul else 3ul);
    arg0=(if op=929ul then a.id else rne.id);
    arg1=(if op=929ul then b.id else a.id); arg2=b.id; arg3=c.id};
  rm=rne; a=a; b=b; c=c; target=target; negative=missing;
}
let addition = packet 922ul pinf pinf missing pinf
let subtract = packet 923ul pinf pinf missing nan
let multiply = packet 924ul pzero ninf missing nan
let divide = packet 925ul pzero pinf missing pzero
let fused = packet 926ul pzero pzero pinf pinf
let square_root = packet 927ul nzero missing missing nzero
let rounded = packet 928ul ninf missing missing ninf
let remainder = packet 929ul nzero pinf missing nzero
let neg_y = {(fp 9ul 905ul) with arity=1ul; arg0=y.id}
let symbolic =
  let p = packet 923ul x y missing missing in
  {p with target={(fp 101ul 922ul) with arity=3ul; arg0=rne.id; arg1=x.id; arg2=neg_y.id};
          negative=neg_y}
let nan_fused = packet 926ul x nan y nan
let directed_addition =
  {(packet 922ul pzero nzero missing nzero) with rm={rne with mode=3ul}}

let positives () : Lemma True =
  assert_norm (classify addition = 922ul);
  assert_norm (classify subtract = 923ul);
  assert_norm (classify multiply = 924ul);
  assert_norm (classify divide = 925ul);
  assert_norm (classify fused = 926ul);
  assert_norm (classify square_root = 927ul);
  assert_norm (classify rounded = 928ul);
  assert_norm (classify remainder = 929ul);
  assert_norm (classify symbolic = 930ul);
  assert_norm (classify nan_fused = 931ul);
  assert_norm (classify directed_addition = 922ul);
  assert_norm (classify (packet 925ul pzero pzero missing nan) = 925ul);
  assert_norm (classify (packet 926ul nan x y nan) = 931ul);
  assert_norm (classify (packet 926ul x y nan nan) = 931ul)

let refusals () : Lemma True =
  assert_norm (classify {addition with target=ninf} = 0ul);
  assert_norm (classify (packet 922ul pzero nzero missing nzero) = 0ul);
  assert_norm (classify {addition with a=x} = 0ul);
  assert_norm (classify {addition with source={addition.source with parameters=1ul}} = 0ul);
  assert_norm (classify {addition with source={addition.source with arity=2ul}} = 0ul);
  assert_norm (classify {addition with source={addition.source with arg2=99ul}} = 0ul);
  assert_norm (classify {fused with source={fused.source with arg3=99ul}} = 0ul);
  assert_norm (classify {addition with b={pinf with sort=101ul}} = 0ul);
  assert_norm (classify {addition with rm={rne with mode=5ul}} = 0ul);
  assert_norm (classify {addition with rm={rne with kind=1ul}} = 0ul);
  assert_norm (classify {addition with target={pinf with sbits=129ul}} = 0ul);
  assert_norm (classify {addition with target={pinf with id=3758096384ul}} = 0ul);
  assert_norm (classify {symbolic with negative={neg_y with arg0=x.id}} = 0ul);
  assert_norm (classify {symbolic with target={symbolic.target with arg0=y.id}} = 0ul);
  assert_norm (classify {symbolic with negative={neg_y with parameters=1ul}} = 0ul);
  assert_norm (classify {nan_fused with target=pzero} = 0ul)
