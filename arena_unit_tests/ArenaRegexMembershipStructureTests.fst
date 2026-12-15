module ArenaRegexMembershipStructureTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = ArenaRegexMembershipTests
module N = Z3.Regex.MembershipDispatch
module T = Z3.Regex.MembershipStructureDispatch
module S = Z3.Regex.RewriteDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module L = FStar.List.Tot

let p = A.atom "condition" bool_sort
let z = A.atom "z" A.word_sort
let concat (a b:expr) = S.binary_expr (get_sort a) op_re_concat "re.++" a b
let eps = N.to_re A.empty
let full = S.full_expr A.regex_sort
let native_choice (p x y:expr) =
  let s = get_sort x in
  App (S.decl op_ite "if" [bool_sort; s; s] s) [p; x; y]
let option_result (x r:expr) = native_choice (T.empty_test x) (C.truth true) (N.member x r)
let union_witness = A.union A.r (N.to_re A.x)
let concat_witness = concat (A.union eps A.r) union_witness
let positive_cases : list (expr & expr) =
  [(N.member A.empty (concat A.r (N.to_re A.x)),
      A.both (N.member A.empty A.r) (C.equal A.empty A.x));
   (N.member A.empty (concat (N.to_re A.x) A.r),
      A.both (C.equal A.empty A.x) (N.member A.empty A.r));
   (N.member A.x (native_choice p (N.to_re A.y) (N.to_re z)),
      C.equal A.x (native_choice p A.y z));
   (N.member A.x (concat (N.to_re A.y) full), C.predicate C.op_prefix A.y A.x);
   (N.member A.x (concat full (N.to_re A.y)), C.predicate C.op_suffix A.y A.x);
   (N.member A.x (A.option_re A.r), option_result A.x A.r);
   (N.member A.x (A.union eps A.r), option_result A.x A.r);
   (N.member A.x (A.union A.r eps), option_result A.x A.r);
   (N.member A.x union_witness, C.truth true);
   (N.member A.x (A.union (N.to_re A.x) A.r), C.truth true);
   (N.member A.x (A.inter A.r (A.compl (N.to_re A.x))), C.truth false);
   (N.member A.x concat_witness, C.truth true);
   (N.member A.x (concat union_witness (A.union A.r eps)), C.truth true);
   (N.member A.a (A.union A.ir (N.to_re A.a)), C.truth true);
   (N.member A.a (concat (N.to_re A.b) (S.full_expr (get_sort A.ir))),
      C.predicate C.op_prefix A.b A.a);
   (N.member A.a (A.union (N.to_re (Q.empty_expr A.int_word)) A.ir),
      option_result A.a A.ir);
   (N.member A.x (A.inter (A.compl (N.to_re A.x)) A.r), C.truth false);
   (N.member A.x (A.compl union_witness), C.truth false);
   (N.member A.x union_witness, N.connective true [C.truth true]);
   (N.member A.a (native_choice p (N.to_re A.a) (N.to_re A.b)),
      C.equal A.a (native_choice p A.a A.b))]
let wrong_choice (e:expr) =
  match e with App f xs -> App { f with int_params = [1] } xs | _ -> e
let negative_cases : list (expr & expr) =
  [(N.member A.x (concat (N.to_re A.y) full), C.predicate C.op_suffix A.y A.x);
   (N.member A.x (concat full (N.to_re A.y)), C.predicate C.op_prefix A.y A.x);
   (N.member A.x (native_choice p (N.to_re A.y) (N.to_re z)),
      C.equal A.x (native_choice p z A.y));
   (N.member A.x (A.option_re A.r), option_result A.y A.r);
   (N.member A.x (A.union eps A.r), C.truth true);
   (N.member A.x (A.union A.r (N.to_re A.y)), C.truth true);
   (N.member A.x (A.inter A.r (N.to_re A.x)), C.truth true);
   (N.member A.x (A.inter A.r (A.compl (N.to_re A.y))), C.truth false);
   (N.member A.x (concat A.r union_witness), C.truth true);
   (N.member A.x (concat (A.union eps A.r) A.r), C.truth true);
   (N.member A.x concat_witness, C.truth false);
   (N.member A.x (A.mutate (native_choice p (N.to_re A.y) (N.to_re z)) "ite" (Some op_ite) []),
      C.equal A.x (native_choice p A.y z));
   (N.member A.empty (concat A.r (N.to_re A.x)),
      A.either (N.member A.empty A.r) (C.equal A.empty A.x));
   (A.mutate (N.member A.x union_witness) "str.in_re" None [], C.truth true);
   (A.mutate (N.member A.x union_witness) "str.in_re" (Some 442) [1], C.truth true);
   (A.wrong_domain (N.member A.x union_witness), C.truth true);
   (N.member (Var 0 A.word_sort) (A.union A.r (N.to_re (Var 0 A.word_sort))), C.truth true);
   (N.member A.a union_witness, C.truth true);
   (N.member A.x (wrong_choice (native_choice p (N.to_re A.y) (N.to_re z))),
      C.equal A.x (native_choice p A.y z));
   (N.member A.x (concat (N.to_re A.y) (S.empty_expr A.regex_sort)),
      C.predicate C.op_prefix A.y A.x)]
let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 40) =
  assert_norm (L.length cases == 40)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (x, y) -> T.check x y) positive_cases);
  assert_norm (L.for_all (fun (x, y) -> not (T.check x y)) negative_cases)
