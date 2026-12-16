module Z3.Arena.Complex.RewriterTests

open FStar.Real
module U = FStar.UInt32
module C = Z3.Complex
module R = Z3.Arena.Complex.Rewriter

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let a : R.node = {
  id = 10ul; kind = 2ul; sort = 7ul; op = 1ul; arity = 2ul;
  arg0 = 2ul; arg1 = 3ul; signature = true;
}
let b : R.node = { a with id = 20ul; arg0 = 4ul; arg1 = 5ul }
let source : R.node = {
  id = 30ul; kind = 2ul; sort = 7ul; op = 4ul; arity = 2ul;
  arg0 = 10ul; arg1 = 20ul; signature = true;
}
let request (op:U.t) : R.request = { source = { source with op = op }; a = a; b = b }
let unary (op kind:U.t) : R.request =
  { (request op) with source = { source with op = op; kind = kind; arity = 1ul } }
let equality : R.request = { (request 8ul) with source = { source with op = 8ul; kind = 0ul } }
let accept_binary ()
  : Lemma (R.classify (request 4ul) == 1ul /\ R.classify (request 5ul) == 2ul /\
           R.classify (request 6ul) == 3ul /\ R.classify (request 7ul) == 4ul) =
  assert_norm (R.classify (request 4ul) == 1ul /\ R.classify (request 5ul) == 2ul /\
               R.classify (request 6ul) == 3ul /\ R.classify (request 7ul) == 4ul)
let accept_unary_equality ()
  : Lemma (R.classify (unary 9ul 2ul) == 5ul /\
           R.classify (unary 2ul 1ul) == 6ul /\ R.classify (unary 3ul 1ul) == 7ul /\
           R.classify equality == 8ul) =
  assert_norm (R.classify (unary 9ul 2ul) == 5ul /\
               R.classify (unary 2ul 1ul) == 6ul /\ R.classify (unary 3ul 1ul) == 7ul /\
               R.classify equality == 8ul)
let refusal_cases ()
  : Lemma (
    R.classify { (request 4ul) with source = { source with signature = false } } == 0ul /\
    R.classify { (request 4ul) with source = { source with arg0 = 9ul } } == 0ul /\
    R.classify { (request 4ul) with source = { source with arity = 3ul } } == 0ul /\
    R.classify { (unary 2ul 1ul) with a = { a with signature = false } } == 0ul /\
    R.classify { equality with b = { b with sort = 8ul } } == 0ul) =
  assert_norm (
    R.classify { (request 4ul) with source = { source with signature = false } } == 0ul /\
    R.classify { (request 4ul) with source = { source with arg0 = 9ul } } == 0ul /\
    R.classify { (request 4ul) with source = { source with arity = 3ul } } == 0ul /\
    R.classify { (unary 2ul 1ul) with a = { a with signature = false } } == 0ul /\
    R.classify { equality with b = { b with sort = 8ul } } == 0ul)
let arbitrary_zero_division (q:C.quotient)
  : Lemma (
    let m : R.interpretation = {
      real_value = (fun _ -> 0.0R); complex_value = (fun _ -> C.zero); quotient = q } in
    (R.lowered m (request 7ul) 4ul).C.re == q.C.apply 0.0R 0.0R /\
    (R.lowered m (request 7ul) 4ul).C.im == q.C.apply 0.0R 0.0R) = ()
