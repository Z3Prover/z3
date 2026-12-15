(* Foreign handles remain owned by the official Z3 OCaml binding. No
   foreign operation constructs checker expressions or checked facts. *)
module Z3.Native.Api
open FStar.All

new val ast : Type0
new val native_sort : Type0

type operator =
  | Not | And | Or | Implies | Eq | Oeq | True | False | Ite | Xor | Distinct
  | Select | Store | ArrayExt | ConstArray | Bvand | Bvor | Bvxor | Bvxnor | Bvnand | Bvnor | Bvnot
  | Bvadd | Bvmul | Bvsub | Bvneg | Bvudiv | Bvurem | Bvextract | Bvconcat | Bvmkbv
  | Bvult | Bvule | Bvuge | Bvshl | Bvlshr | Bvashr | Bvbit2bool | Concat
  | Bvslt | Bvsle | Bvsgt | Bvsge | Bvsdiv | Bvsrem | Bvsmod
  | DatatypeConstructor | DatatypeRecognizer | DatatypeAccessor
  | Add | Mul | Sub | Div | IDiv | Mod | Le | Lt | Ge | Gt | ToReal
  | Rational | BvNumeral
  | Bvzeroextend | Bvsignextend | Bvrepeat
  | Bvrotateleft | Bvrotateright | Bvextrotateleft | Bvextrotateright
  | FfNum | FfAdd | FfMul | FfNeg | FfBitsum
  | Bvbit0 | Bvbit1 | Bvcomp | Bvredor | Bvredand | Bvcarry | Bvxor3
  | Int2bv | Ubv2int | Sbv2int
  | Opaque
  | ToInt | IsInt
  | Bvnego | Bvsdivo | Bvuaddo | Bvusubo | Bvsaddo | Bvssubo
  | Bvumulo | Bvsmulo | BvumulNoovfl | BvsmulNoovfl | BvsmulNoudfl
  | Rem
  | BvudivI | BvuremI | BvsdivI | BvsremI | BvsmodI
  | Divisible
  | Abs
  | SequenceLength
  | Power

noeq
type sort_view =
  | Base : name:string -> sort_view
  | Array : domains:list native_sort -> range:native_sort -> sort_view
  | Applied : symbol:Z3.Ast.Syntax.sort_symbol -> arguments:list native_sort -> sort_view

noeq
type declaration = {
  id: nat;
  name: string;
  unique_name: string;
  op: operator;
  range: native_sort;
  numeral: option (int & int);
  native_kind: int;
  parameters: list int;
}

noeq
type expression_view =
  | Variable : index:nat -> sort:native_sort -> expression_view
  | Application : decl:declaration -> args:list ast -> expression_view
  | Quantified : kind:Z3.Ast.Syntax.quantifier_kind -> sorts:list native_sort -> body:ast -> expression_view

noeq
type parameter_view =
  | ParameterRational : int -> int -> parameter_view
  | ParameterExpression : ast -> parameter_view
  | ParameterUnsupported : parameter_view

(* A recorded finite-field ideal certificate, `(ff-pac (ff-premises ...) ROOT
   (ff-support ...))`, with its node DAG flattened in topological order:
   references are positions in `pac_nodes`, and shared nodes appear once.
   The checker revalidates every field before accepting the certificate. *)
noeq
type ff_pac_node =
  | PacInput : index:int -> ff_pac_node
  | PacAdd : left:int -> right:int -> ff_pac_node
  | PacMul : source:int -> coefficient:ast -> factor:list int -> ff_pac_node

noeq
type ff_pac_view = {
  pac_premises: list ast;
  pac_nodes: list ff_pac_node;
  pac_root: int;
  pac_support: list int;
}

noeq
type proof_view = {
  proof_name: string;
  premises: list ast;
  conclusion: ast;
  farkas: option (list (int & int));
  assumed: option string;
  lp_data: option (string & list parameter_view);
  binding: option (list native_sort & ast);
  instantiations: list ast;
  ff_pac: option ff_pac_view;
}

type clause_action =
  | InputClause
  | LearnedClause
  | TheoryClause
  | DeleteClause

noeq
type clause_view = {
  action: clause_action;
  formula: ast;
  literals: list ast;
  certificate: option ast;
}

noeq
type solve_result =
  | Unsat : assertions:list ast -> proof:ast -> solve_result
  | Sat
  | Unknown : reason:string -> solve_result

val ast_id : ast -> ML nat
val sort_id : native_sort -> ML nat
val view_sort : native_sort -> ML sort_view
val view_expression : ast -> ML expression_view
val view_datatypes : roots:list native_sort -> ML Z3.Datatype.Signature.schema
val view_proof : ast -> ML proof_view
val view_clause_trail : ast -> ML (option (list clause_view & ast))
val solve : smtlib:string -> timeout_ms:nat -> ML solve_result
val solve_with_clause_proofs : smtlib:string -> timeout_ms:nat -> clause_proofs:bool -> ML solve_result
val fail : #a:Type -> message:string -> ML a
