type ast = Z3native.ast
type native_sort = Z3native.sort

type operator =
  | Not | And | Or | Implies | Eq | Oeq | True | False | Ite | Xor | Distinct
  | Select | Store | ArrayExt | ConstArray | Bvand | Bvor | Bvxor | Bvxnor | Bvnand | Bvnor | Bvnot
  | Bvadd | Bvmul | Bvsub | Bvneg | Bvudiv | Bvurem | Bvextract | Bvconcat | Bvmkbv
  | Bvult | Bvule | Bvuge | Bvshl | Bvlshr | Bvashr | Bvbit2bool | Concat
  | Bvslt | Bvsle | Bvsgt | Bvsge | Bvsdiv | Bvsrem | Bvsmod
  | DatatypeConstructor | DatatypeRecognizer | DatatypeAccessor
  | Add | Mul | Sub | Div | IDiv | Mod | Le | Lt | Ge | Gt | ToReal
  | Rational | BvNumeral | Bvzeroextend | Bvsignextend | Bvrepeat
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

type sort_view =
  | Base of string
  | Array of native_sort list * native_sort
  | Applied of Z3_Ast_Syntax.sort_symbol * native_sort list

type declaration = {
  id: Z.t;
  name: string;
  unique_name: string;
  op: operator;
  range: native_sort;
  numeral: (Z.t * Z.t) option;
  native_kind: Z.t;
  parameters: Z.t list;
}

type expression_view =
  | Variable of Z.t * native_sort
  | Application of declaration * ast list
  | Quantified of Z3_Ast_Syntax.quantifier_kind * native_sort list * ast

type parameter_view =
  | ParameterRational of Z.t * Z.t
  | ParameterExpression of ast
  | ParameterUnsupported

type ff_pac_node =
  | PacInput of Z.t
  | PacAdd of Z.t * Z.t
  | PacMul of Z.t * ast * Z.t list

type ff_pac_view = {
  pac_premises: ast list;
  pac_nodes: ff_pac_node list;
  pac_root: Z.t;
  pac_support: Z.t list;
}

type proof_view = {
  proof_name: string;
  premises: ast list;
  conclusion: ast;
  farkas: (Z.t * Z.t) list option;
  assumed: string option;
  lp_data: (string * parameter_view list) option;
  binding: (native_sort list * ast) option;
  instantiations: ast list;
  ff_pac: ff_pac_view option;
}

type clause_action = InputClause | LearnedClause | TheoryClause | DeleteClause

type clause_view = {
  action: clause_action;
  formula: ast;
  literals: ast list;
  certificate: ast option;
}

type solve_result =
  | Unsat of ast list * ast
  | Sat
  | Unknown of string

exception Error of string

let fail message = raise (Error message)
let ctx = Z3native.context_of_ast
let ast_id a = Z.of_int (Z3native.get_ast_id (ctx a) a)
let sort_id s = Z.of_int (Z3native.get_sort_id (ctx s) s)
let symbol c s =
  match Z3enums.symbol_kind_of_int (Z3native.get_symbol_kind c s) with
  | Z3enums.INT_SYMBOL -> string_of_int (Z3native.get_symbol_int c s)
  | Z3enums.STRING_SYMBOL -> Z3native.get_symbol_string c s

let unique prefix id name = Printf.sprintf "%s!%s:%s" prefix (Z.to_string id) name

let view_sort s =
  let c = ctx s in
  let kind = Z3enums.sort_kind_of_int (Z3native.get_sort_kind c s) in
  let name = symbol c (Z3native.get_sort_name c s) in
  match kind with
  | Z3enums.BOOL_SORT -> Applied (Z3_Ast_Syntax.BoolSymbol, [])
  | Z3enums.INT_SORT -> Applied (Z3_Ast_Syntax.IntSymbol, [])
  | Z3enums.REAL_SORT -> Applied (Z3_Ast_Syntax.RealSymbol, [])
  | Z3enums.CHAR_SORT ->
      (match Z3native.global_param_get "encoding" with
       | true, ("bmp" | "ascii") -> Base (unique "sort" (sort_id s) name)
       | _ -> Applied (Z3_Ast_Syntax.CharSymbol, []))
  | Z3enums.BV_SORT ->
      Applied (Z3_Ast_Syntax.BvSymbol (Z.of_int (Z3native.get_bv_sort_size c s)), [])
  | Z3enums.SEQ_SORT -> Applied (Z3_Ast_Syntax.SeqSymbol, [Z3native.get_seq_sort_basis c s])
  | Z3enums.RE_SORT -> Applied (Z3_Ast_Syntax.ReSymbol, [Z3native.get_re_sort_basis c s])
  | Z3enums.DATATYPE_SORT -> Applied (Z3_Ast_Syntax.DatatypeSymbol (sort_id s), [])
  | Z3enums.FLOATING_POINT_SORT ->
      Applied (Z3_Ast_Syntax.FloatSymbol
        (Z.of_int (Z3native.fpa_get_ebits c s), Z.of_int (Z3native.fpa_get_sbits c s)), [])
  | Z3enums.ROUNDING_MODE_SORT -> Applied (Z3_Ast_Syntax.RoundingModeSymbol, [])
  | Z3enums.ARRAY_SORT ->
      let domains = List.init (Z3native.get_array_arity c s)
          (Z3native.get_array_sort_domain_n c s) in
      Array (domains, Z3native.get_array_sort_range c s)
  | Z3enums.FINITE_FIELD_SORT ->
      Applied (Z3_Ast_Syntax.FiniteFieldSymbol (Z.of_string (Z3native.get_finite_field_sort_size c s)), [])
  | _ when Z3native.is_finite_set_sort c s ->
      Applied (Z3_Ast_Syntax.FiniteSetSymbol, [Z3native.get_finite_set_sort_basis c s])
  | _ -> Base (unique "sort" (sort_id s) name)

let operator = function
  | Z3enums.OP_NOT -> Not | Z3enums.OP_AND -> And | Z3enums.OP_OR -> Or
  | Z3enums.OP_IMPLIES -> Implies | Z3enums.OP_EQ -> Eq | Z3enums.OP_OEQ -> Oeq
  | Z3enums.OP_TRUE -> True | Z3enums.OP_FALSE -> False | Z3enums.OP_ITE -> Ite
  | Z3enums.OP_XOR -> Xor | Z3enums.OP_DISTINCT -> Distinct
  | Z3enums.OP_SELECT -> Select | Z3enums.OP_STORE -> Store
  | Z3enums.OP_ARRAY_EXT -> ArrayExt | Z3enums.OP_BAND -> Bvand
  | Z3enums.OP_BOR -> Bvor | Z3enums.OP_BXOR -> Bvxor | Z3enums.OP_BXNOR -> Bvxnor
  | Z3enums.OP_BNAND -> Bvnand | Z3enums.OP_BNOR -> Bvnor
  | Z3enums.OP_BNOT -> Bvnot
  | Z3enums.OP_BADD -> Bvadd | Z3enums.OP_BMUL -> Bvmul
  | Z3enums.OP_BSUB -> Bvsub | Z3enums.OP_BNEG -> Bvneg
  | Z3enums.OP_BUDIV -> Bvudiv | Z3enums.OP_BUREM -> Bvurem
  | Z3enums.OP_EXTRACT -> Bvextract | Z3enums.OP_CONCAT -> Bvconcat
  | Z3enums.OP_ZERO_EXT -> Bvzeroextend
  | Z3enums.OP_SIGN_EXT -> Bvsignextend
  | Z3enums.OP_REPEAT -> Bvrepeat
  | Z3enums.OP_ROTATE_LEFT -> Bvrotateleft
  | Z3enums.OP_ROTATE_RIGHT -> Bvrotateright
  | Z3enums.OP_EXT_ROTATE_LEFT -> Bvextrotateleft
  | Z3enums.OP_EXT_ROTATE_RIGHT -> Bvextrotateright
  | Z3enums.OP_MKBV -> Bvmkbv
  | Z3enums.OP_ULT -> Bvult | Z3enums.OP_ULEQ -> Bvule | Z3enums.OP_UGEQ -> Bvuge
  | Z3enums.OP_SLT -> Bvslt | Z3enums.OP_SLEQ -> Bvsle
  | Z3enums.OP_SGT -> Bvsgt | Z3enums.OP_SGEQ -> Bvsge
  | Z3enums.OP_BSDIV -> Bvsdiv | Z3enums.OP_BSREM -> Bvsrem | Z3enums.OP_BSMOD -> Bvsmod
  | Z3enums.OP_BUDIV_I -> BvudivI | Z3enums.OP_BUREM_I -> BvuremI
  | Z3enums.OP_BSDIV_I -> BvsdivI | Z3enums.OP_BSREM_I -> BvsremI
  | Z3enums.OP_BSMOD_I -> BvsmodI
  | Z3enums.OP_BSHL -> Bvshl | Z3enums.OP_BLSHR -> Bvlshr
  | Z3enums.OP_BASHR -> Bvashr
  | Z3enums.OP_BIT2BOOL -> Bvbit2bool
  | Z3enums.OP_BIT0 -> Bvbit0 | Z3enums.OP_BIT1 -> Bvbit1
  | Z3enums.OP_BCOMP -> Bvcomp | Z3enums.OP_BREDOR -> Bvredor
  | Z3enums.OP_BREDAND -> Bvredand | Z3enums.OP_CARRY -> Bvcarry
  | Z3enums.OP_XOR3 -> Bvxor3
  | Z3enums.OP_INT2BV -> Int2bv
  | Z3enums.OP_BV2INT -> Ubv2int
  | Z3enums.OP_SBV2INT -> Sbv2int
  | Z3enums.OP_BUMUL_NO_OVFL -> BvumulNoovfl
  | Z3enums.OP_BSMUL_NO_OVFL -> BvsmulNoovfl
  | Z3enums.OP_BSMUL_NO_UDFL -> BvsmulNoudfl
  | Z3enums.OP_CONST_ARRAY -> ConstArray
  | Z3enums.OP_DT_CONSTRUCTOR -> DatatypeConstructor
  | Z3enums.OP_DT_RECOGNISER | Z3enums.OP_DT_IS -> DatatypeRecognizer
  | Z3enums.OP_DT_ACCESSOR -> DatatypeAccessor
  | Z3enums.OP_SEQ_CONCAT -> Concat | Z3enums.OP_ADD -> Add | Z3enums.OP_MUL -> Mul
  | Z3enums.OP_SUB | Z3enums.OP_UMINUS -> Sub
  | Z3enums.OP_DIV -> Div | Z3enums.OP_IDIV -> IDiv | Z3enums.OP_MOD -> Mod
  | Z3enums.OP_REM -> Rem
  | Z3enums.OP_ABS -> Abs
  | Z3enums.OP_SEQ_LENGTH -> SequenceLength
  | Z3enums.OP_POWER -> Power
  | Z3enums.OP_LE -> Le | Z3enums.OP_LT -> Lt
  | Z3enums.OP_GE -> Ge | Z3enums.OP_GT -> Gt | Z3enums.OP_TO_REAL -> ToReal
  | Z3enums.OP_TO_INT -> ToInt | Z3enums.OP_IS_INT -> IsInt
  | Z3enums.OP_ANUM -> Rational | Z3enums.OP_BNUM -> BvNumeral
  | Z3enums.OP_FF_NUM -> FfNum | Z3enums.OP_FF_ADD -> FfAdd | Z3enums.OP_FF_MUL -> FfMul
  | Z3enums.OP_FF_NEG -> FfNeg | Z3enums.OP_FF_BITSUM -> FfBitsum
  | _ -> Opaque

let rational text =
  try
    let q = Q.of_string text in
    if Z.sign (Q.den q) <= 0 then fail ("Invalid native rational: " ^ text);
    Q.num q, Q.den q
  with Invalid_argument _ | Division_by_zero ->
    fail ("Invalid native rational: " ^ text)

(* The decimal modulus of a finite-field sort, as reported by the native API. *)
let field_modulus c s =
  let text = Z3native.get_finite_field_sort_size c s in
  match rational text with
  | n, d when Z.equal d Z.one -> n
  | _ -> fail ("Invalid native finite-field modulus: " ^ text)

let app_args c a =
  List.init (Z3native.get_app_num_args c a) (Z3native.get_app_arg c a)

let datatype_parameters c d op =
  let id d = Z.of_int (Z3native.get_func_decl_id c d) in
  if op = DatatypeConstructor then
    [sort_id (Z3native.get_range c d); id d; Z.of_int (Z3native.get_domain_size c d)]
  else if op = DatatypeRecognizer then begin
    if Z3native.get_decl_num_parameters c d <> 1 ||
       Z3enums.parameter_kind_of_int (Z3native.get_decl_parameter_kind c d 0) <>
         Z3enums.PARAMETER_FUNC_DECL
    then fail "Malformed native datatype recognizer";
    let constructor = Z3native.get_decl_func_decl_parameter c d 0 in
    [sort_id (Z3native.get_range c constructor); id constructor]
  end else
    let owner = Z3native.get_domain c d 0 in
    let rec constructors index =
      if index = Z3native.get_datatype_sort_num_constructors c owner then
        fail "Native datatype accessor has no owning constructor";
      let constructor = Z3native.get_datatype_sort_constructor c owner index in
      let rec fields field =
        if field = Z3native.get_domain_size c constructor then constructors (index + 1)
        else if Z3native.is_eq_func_decl c d
                  (Z3native.get_datatype_sort_constructor_accessor c owner index field)
        then [sort_id owner; id constructor; Z.of_int field]
        else fields (field + 1)
      in fields 0
    in constructors 0

let view_datatypes roots =
  let module A = Z3_Ast_Syntax in
  let module S = Z3_Datatype_Signature in
  let converted = Hashtbl.create 16 and seen = Hashtbl.create 16 in
  let rec logical_sort s =
    let id = sort_id s in
    match Hashtbl.find_opt converted id with
    | Some value -> value
    | None ->
        let value = match view_sort s with
          | Base name -> A.BaseSort name
          | Array (domains, range) ->
              A.ArraySort (List.map logical_sort domains, logical_sort range)
          | Applied (symbol, arguments) ->
              A.SortApp (symbol, List.map logical_sort arguments) in
        Hashtbl.add converted id value;
        value
  in
  let declaration c d =
    let op = operator (Z3enums.decl_kind_of_int (Z3native.get_decl_kind c d)) in
    let interp = match op with
      | DatatypeConstructor -> Z3_Datatype_Syntax.op_constructor
      | DatatypeRecognizer -> Z3_Datatype_Syntax.op_recognizer
      | DatatypeAccessor -> Z3_Datatype_Syntax.op_accessor
      | _ -> fail "Non-datatype declaration in native datatype signature" in
    { A.decl_name = symbol c (Z3native.get_decl_name c d);
      domain = List.init (Z3native.get_domain_size c d)
          (fun index -> logical_sort (Z3native.get_domain c d index));
      range = logical_sort (Z3native.get_range c d);
      interp = Some interp; int_params = datatype_parameters c d op }
  in
  let rec nested_datatype s =
    let c = ctx s in
    match Z3enums.sort_kind_of_int (Z3native.get_sort_kind c s) with
    | Z3enums.DATATYPE_SORT -> true
    | Z3enums.SEQ_SORT -> nested_datatype (Z3native.get_seq_sort_basis c s)
    | Z3enums.ARRAY_SORT ->
        List.exists (fun index -> nested_datatype (Z3native.get_array_sort_domain_n c s index))
          (List.init (Z3native.get_array_arity c s) Fun.id) ||
        nested_datatype (Z3native.get_array_sort_range c s)
    | _ -> false
  in
  let rec check_field s =
    let c = ctx s in
    match Z3enums.sort_kind_of_int (Z3native.get_sort_kind c s) with
    | Z3enums.SEQ_SORT ->
        if nested_datatype s then fail "Nested datatype sequence fields are not supported"
    | Z3enums.ARRAY_SORT ->
        List.iter (fun index -> check_field (Z3native.get_array_sort_domain_n c s index))
          (List.init (Z3native.get_array_arity c s) Fun.id);
        check_field (Z3native.get_array_sort_range c s)
    | _ -> ()
  in
  let rec visit sorts cases = function
    | [] -> { S.sorts = List.rev sorts; cases = List.rev cases }
    | s :: rest when Hashtbl.mem seen (sort_id s) -> visit sorts cases rest
    | s :: rest ->
        Hashtbl.add seen (sort_id s) s;
        let c = ctx s in
        match Z3enums.sort_kind_of_int (Z3native.get_sort_kind c s) with
        | Z3enums.DATATYPE_SORT ->
            let count = Z3native.get_datatype_sort_num_constructors c s in
            if count = 0 then fail "Native datatype signature has no constructors";
            let cases', fields = List.init count (fun index ->
                let constructor = Z3native.get_datatype_sort_constructor c s index in
                let arity = Z3native.get_domain_size c constructor in
                { S.constructor = declaration c constructor;
                  recognizer = declaration c (Z3native.get_datatype_sort_recognizer c s index);
                  accessors = List.init arity (fun field ->
                    declaration c (Z3native.get_datatype_sort_constructor_accessor c s index field)) },
                List.init arity (Z3native.get_domain c constructor))
                |> List.split in
            List.iter (List.iter check_field) fields;
            visit (logical_sort s :: sorts) (List.rev_append cases' cases)
              (List.concat fields @ rest)
        | Z3enums.ARRAY_SORT ->
            let domains = List.init (Z3native.get_array_arity c s)
                (Z3native.get_array_sort_domain_n c s) in
            visit sorts cases (domains @ (Z3native.get_array_sort_range c s :: rest))
        | Z3enums.SEQ_SORT ->
            visit sorts cases (Z3native.get_seq_sort_basis c s :: rest)
        | _ -> visit sorts cases rest
  in
  visit [] [] roots

(* Indexed divisibility has public kind OP_INTERNAL. Identify its canonical
   declaration through the constructor, not the printed name. *)
let canonical_divisibility_index c d app =
  if Z3native.get_domain_size c d = 1 &&
     Z3native.get_app_num_args c app = 1 &&
     Z3native.get_decl_num_parameters c d = 1 &&
     Z3enums.parameter_kind_of_int (Z3native.get_decl_parameter_kind c d 0) = Z3enums.PARAMETER_INT &&
     Z3enums.sort_kind_of_int (Z3native.get_sort_kind c (Z3native.get_domain c d 0)) = Z3enums.INT_SORT &&
     Z3enums.sort_kind_of_int (Z3native.get_sort_kind c (Z3native.get_range c d)) = Z3enums.BOOL_SORT
  then
    let k = Z.extract (Z.of_int (Z3native.get_decl_int_parameter c d 0)) 0 32 in
    let numeral = Z3native.mk_numeral c (Z.to_string k) (Z3native.mk_int_sort c) in
    let probe = Z3native.mk_divides c numeral (Z3native.get_app_arg c app 0) in
    let expected = Z3native.get_app_decl c (Z3native.to_app c probe) in
    if Z3native.get_func_decl_id c d = Z3native.get_func_decl_id c expected then Some k else None
  else None

let view_expression a =
  let c = ctx a in
  match Z3enums.ast_kind_of_int (Z3native.get_ast_kind c a) with
  | Z3enums.VAR_AST ->
      Variable (Z.of_int (Z3native.get_index_value c a), Z3native.get_sort c a)
  | Z3enums.QUANTIFIER_AST ->
      let kind =
        if Z3native.is_quantifier_forall c a then Z3_Ast_Syntax.Forall_k
        else if Z3native.is_quantifier_exists c a then Z3_Ast_Syntax.Exists_k
        else if Z3native.is_lambda c a then Z3_Ast_Syntax.Lambda_k
        else fail "Unknown native quantifier kind"
      in
      let sorts = List.init (Z3native.get_quantifier_num_bound c a)
          (Z3native.get_quantifier_bound_sort c a) in
      Quantified (kind, sorts, Z3native.get_quantifier_body c a)
  | Z3enums.APP_AST | Z3enums.NUMERAL_AST ->
      let app = Z3native.to_app c a in
      let d = Z3native.get_app_decl c app in
      let id = Z.of_int (Z3native.get_func_decl_id c d) in
      let native_kind = Z3native.get_decl_kind c d in
      let kind = Z3enums.decl_kind_of_int native_kind in
      let divisor = if kind = Z3enums.OP_INTERNAL then canonical_divisibility_index c d app else None in
      let op = match kind with
        | Z3enums.OP_INTERNAL when Option.is_some divisor -> Divisible
        | Z3enums.OP_INTERNAL ->
            (match symbol c (Z3native.get_decl_name c d) with
             | "bvnego" -> Bvnego | "bvsdivo" -> Bvsdivo
             | "bvuaddo" -> Bvuaddo | "bvusubo" -> Bvusubo
             | "bvsaddo" -> Bvsaddo | "bvssubo" -> Bvssubo
             | "bvumulo" -> Bvumulo | "bvsmulo" -> Bvsmulo
             | _ -> Opaque)
        | kind -> operator kind in
      let op = if (op = ToInt || op = IsInt || op = Abs || op = SequenceLength || op = Power) &&
                  Z3native.get_decl_num_parameters c d <> 0
               then Opaque else op in
      let numeral = if op = Rational || op = BvNumeral || op = FfNum
                    then Some (rational (Z3native.get_numeral_string c a))
                    else None in
      let range = Z3native.get_range c d in
      let parameters = match op with
        | BvudivI | BvuremI | BvsdivI | BvsremI | BvsmodI ->
            let width = Z3native.get_bv_sort_size c range in
            if Z3native.get_domain_size c d <> 2 ||
               Z3native.get_decl_num_parameters c d <> 0 ||
               List.exists (fun i ->
                 Z3native.get_bv_sort_size c (Z3native.get_domain c d i) <> width) [0; 1]
            then fail "Malformed native internal bit-vector division";
            [Z.of_int width]
        | Divisible -> (match divisor with Some k -> [k] | None -> fail "Missing native divisibility index")
        | Bvand | Bvor | Bvxor | Bvxnor | Bvnand | Bvnor | Bvnot | Bvadd | Bvmul | Bvsub | Bvneg |
          Bvudiv | Bvurem | Bvsdiv | Bvsrem | Bvsmod | Bvshl | Bvlshr | Bvashr | BvNumeral | Bvmkbv |
          Bvextrotateleft | Bvextrotateright | Bvbit0 | Bvbit1 | Int2bv ->
            [Z.of_int (Z3native.get_bv_sort_size c range)]
         | Ubv2int | Sbv2int ->
            if Z3native.get_domain_size c d <> 1 then
              fail "Malformed native bit-vector conversion";
            [Z.of_int (Z3native.get_bv_sort_size c (Z3native.get_domain c d 0))]
         | Bvcomp | Bvredor | Bvredand ->
            let arity = if op = Bvcomp then 2 else 1 in
            if Z3native.get_domain_size c d <> arity then
              fail "Malformed native bit-vector comparison/reduction";
            [Z.of_int (Z3native.get_bv_sort_size c (Z3native.get_domain c d 0))]
        | Bvnego | Bvsdivo | Bvuaddo | Bvusubo | Bvsaddo | Bvssubo |
          Bvumulo | Bvsmulo | BvumulNoovfl | BvsmulNoovfl | BvsmulNoudfl ->
           let arity = if op = Bvnego then 1 else 2 in
           if Z3native.get_domain_size c d <> arity ||
              Z3native.get_decl_num_parameters c d <> 0 ||
              Z3enums.sort_kind_of_int (Z3native.get_sort_kind c range) <> Z3enums.BOOL_SORT
           then fail "Malformed native bit-vector overflow predicate";
           let width = Z3native.get_bv_sort_size c (Z3native.get_domain c d 0) in
           if List.exists (fun i ->
               Z3native.get_bv_sort_size c (Z3native.get_domain c d i) <> width)
               (List.init arity Fun.id)
           then fail "Mismatched native bit-vector overflow widths";
           [Z.of_int width]
        | Bvult | Bvule | Bvuge | Bvslt | Bvsle | Bvsgt | Bvsge ->
            if Z3native.get_domain_size c d <> 2 then fail "Malformed native bit-vector comparison";
            [Z.of_int (Z3native.get_bv_sort_size c (Z3native.get_domain c d 0))]
        | Bvextract ->
            if Z3native.get_decl_num_parameters c d <> 2 ||
               Z3native.get_domain_size c d <> 1 ||
               List.exists (fun i -> Z3enums.parameter_kind_of_int
                 (Z3native.get_decl_parameter_kind c d i) <> Z3enums.PARAMETER_INT) [0; 1]
            then fail "Malformed native bit-vector extraction";
            Z.of_int (Z3native.get_bv_sort_size c (Z3native.get_domain c d 0)) ::
            List.init 2 (fun i -> Z.of_int (Z3native.get_decl_int_parameter c d i))
        | Bvzeroextend | Bvsignextend | Bvrepeat | Bvrotateleft | Bvrotateright | Bvbit2bool ->
            if Z3native.get_decl_num_parameters c d <> 1 ||
               Z3native.get_domain_size c d <> 1 ||
               Z3enums.parameter_kind_of_int (Z3native.get_decl_parameter_kind c d 0) <>
                 Z3enums.PARAMETER_INT
            then fail "Malformed native parameterized bit-vector operator";
            let count = Z.of_int (Z3native.get_decl_int_parameter c d 0) in
            (* Z3 stores unsigned rotation counts in signed integer parameters. *)
            let count = if op = Bvrotateleft || op = Bvrotateright
                        then Z.extract count 0 32 else count in
            [Z.of_int (Z3native.get_bv_sort_size c (Z3native.get_domain c d 0));
             count]
        | Bvconcat ->
            List.init (Z3native.get_domain_size c d) (fun i ->
              Z.of_int (Z3native.get_bv_sort_size c (Z3native.get_domain c d i)))
        | DatatypeConstructor | DatatypeRecognizer | DatatypeAccessor ->
            datatype_parameters c d op
        | FfNum | FfAdd | FfMul | FfNeg | FfBitsum -> [field_modulus c range]
        | _ -> [] in
      let name = if op = BvNumeral then "bv"
                 else if op = Rational then Z3native.ast_to_string c a
                 else symbol c (Z3native.get_decl_name c d) in
      let declaration = {
        id; name; unique_name = unique "decl" id name; op;
        range; numeral; native_kind = Z.of_int native_kind; parameters;
      } in
      Application (declaration, app_args c app)
  | _ -> fail "Native object is not an expression"

(* Flattens a recorded `ff-pac` certificate without trusting it: the nodes
   are listed children first, each shared AST once, and references are
   positions in that list. The traversal is iterative and stops before
   expanding more than `max_certificate_nodes` nodes; indices must be Int
   numerals in [0, 2^32). Any other shape yields None, so the step stays an
   unchecked obligation; the F* kernel re-checks every field. *)
exception Malformed_certificate

let max_certificate_nodes = 100000
let max_certificate_index = Z.shift_left Z.one 32

let view_ff_pac c certificate =
  let kind a = Z3enums.sort_kind_of_int (Z3native.get_sort_kind c (Z3native.get_sort c a)) in
  let application a =
    if not (Z3native.is_app c a) then raise Malformed_certificate;
    let app = Z3native.to_app c a in
    symbol c (Z3native.get_decl_name c (Z3native.get_app_decl c app)), app_args c app in
  let arguments a name =
    match application a with
    | n, args when n = name -> args
    | _ -> raise Malformed_certificate in
  let index a =
    if not (Z3native.is_numeral_ast c a) || kind a <> Z3enums.INT_SORT then
      raise Malformed_certificate;
    let value = Z.of_string (Z3native.get_numeral_string c a) in
    if Z.sign value < 0 || Z.geq value max_certificate_index then raise Malformed_certificate;
    value in
  let node a =
    match application a with
    | "ff-input", [i] -> `Input i
    | "ff-add", [l; r] -> `Add (l, r)
    | "ff-mul", s :: coefficient :: factor -> `Mul (s, coefficient, factor)
    | _ -> raise Malformed_certificate in
  let positions = Hashtbl.create 64 in
  let id a = Z3native.get_ast_id c a in
  let position a =
    match Hashtbl.find_opt positions (id a) with
    | Some i -> Z.of_int i
    | None -> raise Malformed_certificate in
  let rec flatten nodes count expanded = function
    | [] -> List.rev nodes
    | `Visit a :: rest when Hashtbl.mem positions (id a) -> flatten nodes count expanded rest
    | `Visit a :: rest ->
        if expanded >= max_certificate_nodes then raise Malformed_certificate;
        let expanded = expanded + 1 in
        (match node a with
         | `Input _ -> flatten nodes count expanded (`Build a :: rest)
         | `Add (l, r) -> flatten nodes count expanded (`Visit l :: `Visit r :: `Build a :: rest)
         | `Mul (s, _, _) -> flatten nodes count expanded (`Visit s :: `Build a :: rest))
    | `Build a :: rest when Hashtbl.mem positions (id a) -> flatten nodes count expanded rest
    | `Build a :: rest ->
        if count >= max_certificate_nodes then raise Malformed_certificate;
        let value = match node a with
          | `Input i -> PacInput (index i)
          | `Add (l, r) -> PacAdd (position l, position r)
          | `Mul (s, coefficient, factor) ->
              if kind coefficient <> Z3enums.FINITE_FIELD_SORT then raise Malformed_certificate;
              PacMul (position s, coefficient, List.map index factor) in
        Hashtbl.add positions (id a) count;
        flatten (value :: nodes) (count + 1) expanded rest in
  try
    match application certificate with
    | "ff-pac", [premises; root; support] ->
        let premises = arguments premises "ff-premises" in
        if List.exists (fun p -> kind p <> Z3enums.BOOL_SORT) premises then
          raise Malformed_certificate;
        let support = List.map index (arguments support "ff-support") in
        let nodes = flatten [] 0 0 [`Visit root] in
        Some { pac_premises = premises; pac_nodes = nodes; pac_root = position root;
               pac_support = support }
    | _ -> None
  with Malformed_certificate -> None

let view_proof a =
  let c = ctx a in
  if not (Z3native.is_app c a) then fail "Native proof node is not an application";
  let app = Z3native.to_app c a in
  let d = Z3native.get_app_decl c app in
  let name = symbol c (Z3native.get_decl_name c d) in
  let args = app_args c app in
  let conclusion, premises =
    match List.rev args with
    | conclusion :: rest ->
        let is_proof e = Z3enums.sort_kind_of_int
            (Z3native.get_sort_kind c (Z3native.get_sort c e)) = Z3enums.UNKNOWN_SORT in
        conclusion, List.filter is_proof (List.rev rest)
    | [] -> fail ("Native proof has no conclusion: " ^ name)
  in
  let count = Z3native.get_decl_num_parameters c d in
  let parameter_kind i =
    Z3enums.parameter_kind_of_int (Z3native.get_decl_parameter_kind c d i) in
  let parameter_symbol i =
    if parameter_kind i = Z3enums.PARAMETER_SYMBOL then
      Some (symbol c (Z3native.get_decl_symbol_parameter c d i))
    else None in
  let arithmetic_hint =
    if name = "th-lemma" && count >= 2 && parameter_symbol 0 = Some "arith"
    then parameter_symbol 1 else None in
  let rational_parameter i =
    match parameter_kind i with
    | Z3enums.PARAMETER_RATIONAL ->
        rational (Z3native.get_decl_rational_parameter c d i)
    | Z3enums.PARAMETER_INT ->
        Z.of_int (Z3native.get_decl_int_parameter c d i), Z.one
    | _ -> fail "Non-rational native arithmetic coefficient" in
  let farkas =
    if arithmetic_hint = Some "farkas" || arithmetic_hint = Some "bound" then
      Some (List.init (count - 2) (fun i -> rational_parameter (i + 2)))
    else if arithmetic_hint = Some "assign-bounds" then
      let coefficients = List.init (count - 2) (fun i -> rational_parameter (i + 2)) in
      (* The propagated bound has implicit unit weight. In clausal proofs it
         precedes the antecedents; otherwise it follows the proof premises. *)
      Some (if premises = [] then (Z.one, Z.one) :: coefficients
            else coefficients @ [Z.one, Z.one])
    else if arithmetic_hint = Some "lp-linear" && count >= 3 then
      (* These are candidate coefficients, not a trusted replay result. The F*
         arithmetic kernel checks them against every actual premise/conclusion. *)
      Some ((Z.zero, Z.one) :: List.init (count - 3) (fun i -> rational_parameter (i + 3)))
    else if (arithmetic_hint = Some "lp-input" || arithmetic_hint = Some "lp-discharge") &&
            count = 3 && (List.length premises = 1 || List.length premises = 2) then
      Some ((Z.zero, Z.one) :: List.init (List.length premises) (fun _ -> Z.one, Z.one))
    else None
  in
  let assumed =
    if name = "th-lemma" && count = 3 &&
       parameter_symbol 0 = Some "arith" && parameter_symbol 1 = Some "assumed"
    then parameter_symbol 2 else None in
  let proof_name =
    if arithmetic_hint = Some "bound" then "arith/bound"
    else if arithmetic_hint = Some "lp-context" then "def-axiom"
    else match arithmetic_hint, farkas with
    | Some tag, None when String.starts_with ~prefix:"lp-" tag -> "arith/" ^ tag
    | _ -> name in
  let lp_data =
    match arithmetic_hint with
    | Some tag when String.starts_with ~prefix:"lp-" tag ->
        let parameters = List.init (count - 2) (fun offset ->
            let i = offset + 2 in
            match parameter_kind i with
            | Z3enums.PARAMETER_RATIONAL ->
                let n, den = rational_parameter i in ParameterRational (n, den)
            | Z3enums.PARAMETER_AST ->
                let value = Z3native.get_decl_ast_parameter c d i in
                (match Z3enums.ast_kind_of_int (Z3native.get_ast_kind c value) with
                 | Z3enums.APP_AST | Z3enums.NUMERAL_AST | Z3enums.VAR_AST
                 | Z3enums.QUANTIFIER_AST -> ParameterExpression value
                 | _ -> ParameterUnsupported)
            | _ -> ParameterUnsupported) in
        Some (tag, parameters)
    | _ -> None in
  let binding =
    if Z3enums.decl_kind_of_int (Z3native.get_decl_kind c d) = Z3enums.OP_PR_BIND then
      match args with
      | [lambda] when Z3native.is_lambda c lambda ->
          let sorts = List.init (Z3native.get_quantifier_num_bound c lambda)
              (Z3native.get_quantifier_bound_sort c lambda) in
          Some (sorts, Z3native.get_quantifier_body c lambda)
      | _ -> fail "Malformed native proof binder"
    else None in
  let instantiations =
    let kind = Z3enums.decl_kind_of_int (Z3native.get_decl_kind c d) in
    if kind = Z3enums.OP_PR_QUANT_INST || kind = Z3enums.OP_PR_SKOLEMIZE then
      List.init count (fun i ->
          if parameter_kind i <> Z3enums.PARAMETER_AST then
            fail "Malformed native quantified instance parameter";
          Z3native.get_decl_ast_parameter c d i)
    else [] in
  let ff_pac =
    if name = "th-lemma" && count = 3 && parameter_symbol 0 = Some "ff" &&
       parameter_symbol 1 = Some "pac" && parameter_kind 2 = Z3enums.PARAMETER_AST
    then view_ff_pac c (Z3native.get_decl_ast_parameter c d 2)
    else None in
  { proof_name; premises; conclusion; farkas; assumed; lp_data; binding; instantiations; ff_pac }

let view_clause_trail a =
  let c = ctx a in
  let kind a =
    if not (Z3native.is_app c a) then fail "Clause proof entry is not an application";
    Z3enums.decl_kind_of_int
      (Z3native.get_decl_kind c (Z3native.get_app_decl c (Z3native.to_app c a))) in
  if kind a <> Z3enums.OP_PR_CLAUSE_TRAIL then None
  else
    let args = app_args c (Z3native.to_app c a) in
    let conclusion, entries = match List.rev args with
      | conclusion :: entries -> conclusion, List.rev entries
      | [] -> fail "Clause proof trail has no conclusion" in
    let entry a =
      let action = match kind a with
        | Z3enums.OP_PR_ASSUMPTION_ADD -> InputClause
        | Z3enums.OP_PR_LEMMA_ADD -> LearnedClause
        | Z3enums.OP_PR_TH_ASSUMPTION_ADD | Z3enums.OP_PR_TH_LEMMA_ADD -> TheoryClause
        | Z3enums.OP_PR_REDUNDANT_DEL -> DeleteClause
        | _ -> fail "Unknown clause proof entry kind" in
      let certificate, formula = match app_args c (Z3native.to_app c a) with
        | [formula] -> None, formula
        | [certificate; formula] when action <> DeleteClause ->
            Some certificate, formula
        | _ -> fail "Malformed clause proof entry" in
      if Z3enums.sort_kind_of_int
           (Z3native.get_sort_kind c (Z3native.get_sort c formula)) <> Z3enums.BOOL_SORT
      then fail "Clause proof conclusion is not Boolean";
      let formula, literals =
        match kind formula with
        | Z3enums.OP_OR ->
            let literals = app_args c (Z3native.to_app c formula) in
            (match literals with
             | [literal] -> literal, literals
             | _ -> formula, literals)
        | Z3enums.OP_FALSE -> formula, []
        | _ -> formula, [formula] in
      { action; formula; literals; certificate }
    in
    Some (List.map entry entries, conclusion)

let create_context timeout_ms =
  if Z.sign timeout_ms < 0 || Z.gt timeout_ms (Z.of_string "4294967295")
  then fail "Solver timeout must be between 0 and 4294967295 milliseconds";
  let config = Z3native.mk_config () in
  Z3native.set_param_value config "proof" "true";
  Z3native.set_param_value config "timeout" (Z.to_string timeout_ms);
  let c = Z3native.mk_context_rc config in
  Z3native.del_config config;
  Z3native.set_internal_error_handler c;
  Z3native.enable_concurrent_dec_ref c;
  c

let solve_with_clause_proofs input timeout_ms clause_proofs =
  let c = create_context timeout_ms in
  let solver = Z3native.mk_solver c in
  let formulas = Z3native.parse_smtlib2_string c input 0 [] [] 0 [] [] in
  let assertions = List.init (Z3native.ast_vector_size c formulas)
      (Z3native.ast_vector_get c formulas) in
  if clause_proofs then (
    let params = Z3native.mk_params c in
    Z3native.params_set_bool c params (Z3native.mk_string_symbol c "clause_proof") true;
    Z3native.solver_set_params c solver params);
  List.iter (Z3native.solver_assert c solver) assertions;
  match Z3native.solver_check c solver with
  | -1 -> Unsat (assertions, Z3native.solver_get_proof c solver)
  | 1 -> Sat
  | 0 -> Unknown (Z3native.solver_get_reason_unknown c solver)
  | _ -> fail "Invalid native solver status"

let solve input timeout_ms = solve_with_clause_proofs input timeout_ms false

let version () = Z3.Version.to_string
