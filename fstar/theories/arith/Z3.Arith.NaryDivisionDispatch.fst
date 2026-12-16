module Z3.Arith.NaryDivisionDispatch

open Z3.Ast.Syntax
module L = FStar.List.Tot
module N = Z3.Arith.NaryDivision

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let lemma_binary (#a:Type0) (m:interpretation a) (c:carrier) (x y:expr)
  : Lemma (value m (App (declaration c 2) [x; y]) ==
           m.divide c (value m x) (value m y)) =
  (match c with
   | Integer -> assert_norm (operation_of (declaration Integer 2) 2 == Some Integer)
   | Real -> assert_norm (operation_of (declaration Real 2) 2 == Some Real));
  assert_norm (L.length [x; y] == 2);
  assert (operation_of (declaration c 2) 2 == Some c);
  assert (values m [] == []);
  assert (values m [y] == [value m y]);
  assert (N.left_fold (m.divide c) (value m x) [value m y] ==
          m.divide c (value m x) (value m y))

let rec lemma_lower (#a:Type0) (m:interpretation a) (c:carrier) (first:expr) (rest:list expr)
  : Lemma (ensures value m (lower c first rest) ==
                   N.left_fold (m.divide c) (value m first) (values m rest))
          (decreases rest) =
  match rest with
  | [] -> ()
  | x :: tail ->
    lemma_binary m c first x;
    lemma_lower m c (App (declaration c 2) [first; x]) tail

let lemma_one_way (#a:Type0) (m:interpretation a) (left right:expr)
  : Lemma (requires one_way left right)
          (ensures value m left == value m right) =
  match left with
  | App f (x :: y :: z :: tail) ->
    (match operation_of f (L.length (x :: y :: z :: tail)) with
     | Some c -> lemma_lower m c x (y :: z :: tail)
     | None -> ())
  | _ -> ()

#push-options "--fuel 0 --ifuel 0"
let lemma_check (#a:Type0) (m:interpretation a) (left right:expr) =
  if one_way left right then lemma_one_way m left right
  else lemma_one_way m right left
#pop-options
