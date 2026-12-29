module Z3.Bv.XnorTests

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module K = Z3.Bv.Bitwise
module L = FStar.List.Tot
module X = Z3.Bv.Xnor

let variable (w:pos) (name:string) : expr =
  App { decl_name = name; domain = []; range = B.bv_sort w;
        interp = None; int_params = [] } []

let app (w:pos) (op:decl_kind) (args:list expr) : expr =
  App { decl_name = "bitwise"; domain = L.map (fun _ -> B.bv_sort w) args;
        range = B.bv_sort w; interp = Some op; int_params = [w] } args

let cases (w:pos) : bool =
  let a = variable w "a" in
  let b = variable w "b" in
  let c = variable w "c" in
  let d = variable w "d" in
  let e = variable w "e" in
  let not_ t = app w B.op_not [t] in
  let xor xs = app w B.op_xor xs in
  let xnor xs = app w B.op_xnor xs in
  let check a b =
    if w <= 8 then K.check a b
    else K.check_bit w 0 a b && K.check_bit w (w - 1) a b in
  check (xnor [a]) (not_ a) &&
  not (check (xnor [a]) a) &&
  check (xnor [a; b]) (not_ (xor [a; b])) &&
  check (xnor [a; b; c]) (xor [a; b; c]) &&
  not (check (xnor [a; b; c]) (not_ (xor [a; b; c]))) &&
  check (xnor [a; b; c; d]) (not_ (xor [a; b; c; d])) &&
  not (check (xnor [a; b; c; d]) (xor [a; b; c; d])) &&
  check (xnor [a; b; c; d; e]) (xor [a; b; c; d; e]) &&
  not (check (xnor []) (not_ (xor [])))

let guards () : bool =
  let a = variable 8 "a" in
  let b = variable 8 "b" in
  let c = variable 8 "c" in
  let args = [a; b; c] in
  let target = app 8 B.op_xor args in
  let f = { decl_name = "bad-xnor"; domain = L.map (fun _ -> B.bv_sort 8) args;
            range = B.bv_sort 8; interp = Some B.op_xnor; int_params = [8] } in
  not (K.check (App { f with int_params = [8; 0] } args) target) &&
  not (K.check (App { f with int_params = [4] } args) target) &&
  not (K.check (App { f with domain = [B.bv_sort 8] } args) target) &&
  not (K.check (App { f with range = bool_sort } args) target)

let lemma_cases () : Lemma True =
  assert_norm (X.evaluate [] == None);
  assert_norm (X.evaluate [false] == Some true);
  assert_norm (X.evaluate [false; false] == Some true);
  assert_norm (X.evaluate [false; false; false] == Some false);
  assert_norm (X.evaluate [false; false; false; false] == Some true);
  assert_norm (X.evaluate [false; false; false; false; false] == Some false);
  assert_norm (cases 1);
  assert_norm (cases 8);
  assert_norm (cases 65);
  assert_norm (cases 256);
  assert_norm (guards ())
