module Z3.Arith.Integer.Semantics

open Z3.Ast.Syntax
open Z3.Ast.Tags
module A = Z3.Arith.Linear.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module L = FStar.List.Tot

let rec lemma_registered_sort (sigma:V.signature) (f:func_decl)
  : Lemma (requires L.mem f sigma)
          (ensures V.datatype_sort sigma f.range)
          (decreases sigma) =
  match sigma with [] -> () | g :: rest -> if f <> g then lemma_registered_sort rest f

let lemma_value (#base:sort -> Type0) (s:S.checked_schema) (integers:carrier base)
                (v:V.value base (S.signature s) A.int_s)
  : Lemma (value s integers (number s integers v) == v) =
  match v with
  | V.Scalar _ _ -> ()
  | V.Constructor f _ -> lemma_registered_sort (S.signature s) f

let lemma_number (#base:sort -> Type0) (s:S.checked_schema) (integers:carrier base) (n:int)
  : Lemma (number s integers (value s integers n) == n) = ()

let rec lemma_argument_sorts (args:list expr) (ss:list sort)
  : Lemma (requires sorts_match args ss)
          (ensures L.map get_sort args == ss /\
                   L.length args == L.length ss /\
                   A.same_sort A.int_s args == integer_sorts ss)
          (decreases args) =
  match args, ss with
  | a :: rest, t :: tail ->
    V.lemma_sort_eq (get_sort a) t;
    lemma_argument_sorts rest tail
  | _, _ -> ()

let rec lemma_dummy_sorts (ss:list sort)
  : Lemma (L.map get_sort (S.dummy_fields ss) == ss /\
           L.length (S.dummy_fields ss) == L.length ss /\
           A.same_sort A.int_s (S.dummy_fields ss) == integer_sorts ss)
          (decreases ss) =
  match ss with [] -> () | _ :: rest -> lemma_dummy_sorts rest

let lemma_calculate (f:func_decl) (args:list expr) (op:A.operation)
  : Lemma (requires f.range == A.int_s /\ sorts_match args f.domain /\
                    A.operation_of f args == Some op)
          (ensures (op == A.Add \/ op == A.Mul \/ op == A.Sub) /\
                   classify f == Calculate op /\ integer_sorts f.domain) =
  lemma_argument_sorts args f.domain;
  lemma_dummy_sorts f.domain;
  match args with
  | [] -> ()
  | [_] -> ()
  | [_; _] -> ()
  | _ -> ()
