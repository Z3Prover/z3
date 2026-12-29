module N = Z3_Native_Api
module B = Z3_Native_Proof
module P = Z3_Document_Syntax
module PS = Z3_Document_Syntax
module U = Z3_Proof_Syntax
module US = Z3_Proof_Syntax
module BS = Z3_Proof_BinderScope
module A = Z3_Ast_Syntax
module C = Z3_Arith_Linear_Certificate
module G = Z3_Arith_Linear_GomorySyntax
module S = Z3_Datatype_Signature
module SP = Z3_Proof_Checker
module R = Z3_Proof_Clause

let fixture_sort = function
  | "Bool" -> A.SortApp (A.BoolSymbol, [])
  | "Int" -> A.SortApp (A.IntSymbol, [])
  | "Real" -> A.SortApp (A.RealSymbol, [])
  | "SeqInt" -> A.SortApp (A.SeqSymbol, [A.SortApp (A.IntSymbol, [])])
  | name ->
      let indexed prefix symbol =
        if String.starts_with ~prefix name then
          let suffix = String.sub name (String.length prefix) (String.length name - String.length prefix) in
          try
            let n = Z.of_string suffix in
            if Z.to_string n = suffix then Some (A.SortApp (symbol n, [])) else None
          with Invalid_argument _ -> None
        else None in
      match indexed "BV" (fun w -> A.BvSymbol w) with
      | Some sort -> sort
      | None ->
          (match indexed "FF" (fun p -> A.FiniteFieldSymbol p) with
           | Some sort -> sort | None -> A.BaseSort name)

let require condition message = if not condition then failwith message

let context () =
  let config = Z3native.mk_config () in
  Z3native.set_param_value config "proof" "true";
  let c = Z3native.mk_context_rc config in
  Z3native.del_config config;
  Z3native.set_internal_error_handler c;
  c

let parse c text =
  let vector = Z3native.parse_smtlib2_string c text 0 [] [] 0 [] [] in
  List.init (Z3native.ast_vector_size c vector) (Z3native.ast_vector_get c vector)

let unsat text =
  match N.solve text Z.zero with
  | N.Unsat (assertions, proof) -> assertions, proof
  | _ -> failwith "expected an UNSAT proof"

let document text =
  let assertions, proof = unsat text in
  B.marshal assertions proof

let shared_expressions () =
  let c = context () in
  let assertions = parse c
      "(declare-fun f (Int Int) Int)(declare-const x Int)\
       (assert (= (f x x) (f x x)))" in
  let root = List.hd assertions in
  let st = B.marshal_expressions (B.empty_state ()) [root; root] in
  let value = B.cached_expression st root in
  (match value with
   | A.App (_, [left; right]) ->
       require (left == right) "shared application was allocated twice";
       (match left with
        | A.App (_, [x; y]) -> require (x == y) "shared constant was allocated twice"
        | _ -> failwith "expected binary application")
   | _ -> failwith "expected equality");
  let again = B.marshal_expressions st assertions in
  require (value == B.cached_expression again root) "cache did not reuse the same OCaml value";
  require (List.length again.all_expressions = 3) "expression was inserted more than once";
  Gc.full_major ();
  require (value == B.cached_expression again root) "cache failed after collection"

let negated_bitwise_transport () =
  List.iter (fun (name, tag) ->
      List.iter (fun width ->
          let c = context () in
          let assertions = parse c (Printf.sprintf
              "(declare-const x (_ BitVec %d))(declare-const y (_ BitVec %d))\
               (assert (= (%s x y) (_ bv0 %d)))" width width name width) in
          let root = List.hd assertions in
          let st = B.marshal_expressions (B.empty_state ()) [root] in
          match B.cached_expression st root with
          | A.App (_, [A.App (f, [_; _]); _]) ->
              require (f.interp = Some tag) "negated bitwise transport lost its operator tag";
              require (f.int_params = [Z.of_int width]) "negated bitwise transport lost its width"
          | _ -> failwith "expected a binary negated bitwise application") [1; 8; 65; 256])
    ["bvxnor", Z3_Bv_Syntax.op_xnor; "bvnand", Z3_Bv_Syntax.op_nand; "bvnor", Z3_Bv_Syntax.op_nor]

let conversion_transport () =
  List.iter (fun width ->
      let word = fixture_sort (Printf.sprintf "BV%d" width) in
      let integer = fixture_sort "Int" in
      List.iter (fun (text, tag, domain, range) ->
          let c = context () in
          let root = List.hd (parse c text) in
          let st = B.marshal_expressions (B.empty_state ()) [root] in
          match B.cached_expression st root with
          | A.App (_, [A.App (f, [_]); _]) ->
              require (f.interp = Some tag) "conversion transport lost its operator tag";
              require (f.int_params = [Z.of_int width]) "conversion transport lost its bit-vector width";
              require (f.domain = [domain] && f.range = range) "conversion transport changed its sorts"
          | _ -> failwith "expected a unary integer/bit-vector conversion")
        [Printf.sprintf "(declare-const n Int)(assert (= ((_ int_to_bv %d) n) (_ bv0 %d)))" width width,
           Z3_Bv_Syntax.op_int2bv, integer, word;
         Printf.sprintf "(declare-const x (_ BitVec %d))(assert (= (ubv_to_int x) 0))" width,
           Z3_Bv_Syntax.op_ubv2int, word, integer;
         Printf.sprintf "(declare-const x (_ BitVec %d))(assert (= (sbv_to_int x) 0))" width,
           Z3_Bv_Syntax.op_sbv2int, word, integer])
    [1; 8; 65; 256]

let overflow_transport () =
  List.iter (fun width ->
      let word = fixture_sort (Printf.sprintf "BV%d" width) in
      List.iter (fun (name, tag, unary) ->
          let c = context () in
          let root = List.hd (parse c (Printf.sprintf
              "(declare-const x (_ BitVec %d))(declare-const y (_ BitVec %d))\
               (assert (%s x%s))" width width name (if unary then "" else " y"))) in
          let st = B.marshal_expressions (B.empty_state ()) [root] in
          match B.cached_expression st root with
          | A.App (f, args) ->
              require (f.interp = Some tag) "overflow transport lost its operator tag";
              require (f.int_params = [Z.of_int width]) "overflow transport lost its width";
              require (f.range = fixture_sort "Bool" &&
                       f.domain = List.map (fun _ -> word) args &&
                       List.length args = (if unary then 1 else 2))
                "overflow transport changed its signature"
          | _ -> failwith "expected a bit-vector overflow predicate")
        ["bvnego", Z3_Bv_Syntax.op_nego, true;
         "bvsdivo", Z3_Bv_Syntax.op_sdivo, false;
         "bvuaddo", Z3_Bv_Syntax.op_uaddo, false;
         "bvusubo", Z3_Bv_Syntax.op_usubo, false;
         "bvsaddo", Z3_Bv_Syntax.op_saddo, false;
         "bvssubo", Z3_Bv_Syntax.op_ssubo, false;
         "bvumulo", Z3_Bv_Syntax.op_umulo, false;
         "bvsmulo", Z3_Bv_Syntax.op_smulo, false;
         "bvumul_noovfl", Z3_Bv_Syntax.op_umul_noovfl, false;
         "bvsmul_noovfl", Z3_Bv_Syntax.op_smul_noovfl, false;
         "bvsmul_noudfl", Z3_Bv_Syntax.op_smul_noudfl, false])
    [1; 8; 65; 256];
  let c = context () in
  let word = Z3native.mk_bv_sort c 8 in
  let name = Z3native.mk_string_symbol c "bvnego" in
  let declaration = Z3native.mk_func_decl c name 1 [word] (Z3native.mk_bool_sort c) in
  let x = Z3native.mk_const c (Z3native.mk_string_symbol c "x") word in
  let root = Z3native.mk_app c declaration 1 [x] in
  let st = B.marshal_expressions (B.empty_state ()) [root] in
  match B.cached_expression st root with
  | A.App (f, [_]) ->
      require (f.interp = None) "a user overflow namesake was interpreted as a builtin"
  | _ -> failwith "expected an uninterpreted overflow namesake"

let internal_division_transport () =
  List.iter (fun width ->
      List.iter (fun (tag, make) ->
          let c = context () in
          let word = Z3native.mk_bv_sort c width in
          let variable name = Z3native.mk_const c (Z3native.mk_string_symbol c name) word in
          let x = variable "x" in
          let y = variable "y" in
          let params = Z3native.mk_params c in
          Z3native.params_set_bool c params (Z3native.mk_string_symbol c "hi_div0") true;
          let root = Z3native.simplify_ex c (make c x y) params in
          let st = B.marshal_expressions (B.empty_state ()) [root] in
          match B.cached_expression st root with
          | A.App (f, [_; _]) ->
              let word = fixture_sort (Printf.sprintf "BV%d" width) in
              require (f.interp = Some tag) "internal division transport lost its operator tag";
              require (f.int_params = [Z.of_int width]) "internal division transport lost its width";
              require (f.domain = [word; word] && f.range = word)
                "internal division transport changed its signature"
          | _ -> failwith "expected a binary internal division application")
        [Z3_Bv_Syntax.op_udiv_i, Z3native.mk_bvudiv;
         Z3_Bv_Syntax.op_urem_i, Z3native.mk_bvurem;
         Z3_Bv_Syntax.op_sdiv_i, Z3native.mk_bvsdiv;
         Z3_Bv_Syntax.op_srem_i, Z3native.mk_bvsrem;
         Z3_Bv_Syntax.op_smod_i, Z3native.mk_bvsmod])
    [1; 8; 65; 256];
  let c = context () in
  let word = Z3native.mk_bv_sort c 8 in
  let declaration = Z3native.mk_func_decl c (Z3native.mk_string_symbol c "bvudiv_i") 2 [word; word] word in
  let x = Z3native.mk_const c (Z3native.mk_string_symbol c "x") word in
  let root = Z3native.mk_app c declaration 2 [x; x] in
  let st = B.marshal_expressions (B.empty_state ()) [root] in
  match B.cached_expression st root with
  | A.App (f, [_; _]) ->
      require (f.interp = None) "a user division namesake was interpreted as a builtin"
  | _ -> failwith "expected an uninterpreted division namesake"

let deep_expression () =
  let c = context () in
  let int_sort = Z3native.mk_int_sort c in
  let symbol s = Z3native.mk_string_symbol c s in
  let decl = Z3native.mk_func_decl c (symbol "f") 1 [int_sort] int_sort in
  let root = ref (Z3native.mk_const c (symbol "x") int_sort) in
  for _ = 1 to 12000 do root := Z3native.mk_app c decl 1 [!root] done;
  let st = B.marshal_expressions (B.empty_state ()) [!root; !root] in
  require (List.length st.all_expressions = 12001) "deep DAG was not traversed once"

let proof_cache () =
  let assertions, proof = unsat
      "(declare-const p Bool)(declare-const q Bool)\
       (assert (or p q))(assert (not p))(assert (not q))" in
  let st = B.marshal_expressions (B.empty_state ()) assertions in
  let st = B.marshal_proof_jobs st [B.VisitProof proof] in
  let count = st.next_proof in
  let repeated = B.marshal_proof_jobs st [B.VisitProof proof; B.VisitProof proof] in
  require (Z.equal count repeated.next_proof) "proof DAG was inserted twice";
  require (st.entries == repeated.entries) "proof cache rebuilt checked entries"

let exact_numerals () =
  let c = context () in
  let n = Z.of_string "123456789012345678901234567890123456789" in
  let source = Printf.sprintf
      "(declare-const x Real)(assert (= x (/ %s 97)))" (Z.to_string n) in
  let st = B.marshal_expressions (B.empty_state ()) (parse c source) in
  require (List.exists (function
      | A.App (d, []) when d.interp = Some Z3_Ast_Tags.op_num_rational ->
          d.int_params = [n; Z.one]
      | _ -> false) st.all_expressions) "large numeral was truncated";
  let q = N.rational "-123456789012345678901234567890/97" in
  require (q = (Z.of_string "-123456789012345678901234567890", Z.of_int 97))
    "foreign rational was rounded"

let pretty_expressions () =
  let c = context () in
  let declarations =
    "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)\
     (declare-const x Int)(declare-const y Int)(declare-const z Int)" in
  let check source expected arithmetic =
    let assertions = parse c
        (declarations ^ "(assert " ^ (if arithmetic then "(= " ^ source ^ " 0)" else source) ^ ")") in
    let st = B.marshal_expressions (B.empty_state ()) assertions in
    let value = B.cached_expression st (List.hd assertions) in
    let value = if arithmetic then match value with
        | A.App (_, [left; _]) -> left
        | _ -> failwith "expected equality"
      else value in
    let actual = Z3_Native_Cli.pretty_expr value in
    require (actual = expected) ("pretty expression: " ^ actual ^ "; expected: " ^ expected) in
  List.iter (fun (source, expected, arithmetic) -> check source expected arithmetic)
    ["(and p (or q r))", "p and (q or r)", false;
     "(or (and p q) r)", "p and q or r", false;
     "(= p (= q r))", "p = (q = r)", false;
     "(+ x (* y z))", "x + y * z", true;
     "(* (+ x y) z)", "(x + y) * z", true;
     "(- x (- y z))", "x - (y - z)", true;
     "(- (- x))", "-(-x)", true;
     "(not (<= (+ x (* y z)) 0))", "not (x + y * z <= 0)", false];
  let fake = A.App ({ A.decl_name = "and"; domain = []; range = (A.SortApp (A.BoolSymbol, []));
                     interp = None; int_params = [] }, []) in
  require (Z3_Native_Cli.pretty_expr fake = "|and|") "uninterpreted connective was printed as logic";
  (* Hand-built shapes shared with the Cherry driver's expression rows (runtime/cherry/tests.cpp pretty_regressions
     expects the same strings): binders, numerals, names, sorts and bounds. *)
  let module V = Z3_Ast_Tags in
  let bool_s = (A.SortApp (A.BoolSymbol, [])) and int_s = (A.SortApp (A.IntSymbol, [])) and real_s = (A.SortApp (A.RealSymbol, [])) in
  let app name domain range interp args =
    A.App ({ A.decl_name = name; domain; range; interp; int_params = [] }, args) in
  let constant name range = app name [] range None [] in
  let numeral n d range =
    A.App ({ A.decl_name = "numeral"; domain = []; range; interp = Some V.op_num_rational;
             int_params = [n; d] }, []) in
  let var i s = A.Var (Z.of_int i, s) in
  let x = constant "decl!3:x" int_s and p = constant "decl!1:p" bool_s and q = constant "decl!2:q" bool_s in
  let binary kind token a b = app token [int_s; int_s] (if kind = V.op_eq then bool_s else int_s) (Some kind) [a; b] in
  let disjunction a b = app "or" [bool_s; bool_s] bool_s (Some V.op_or) [a; b] in
  let negation a = app "not" [bool_s] bool_s (Some V.op_not) [a] in
  let ten n = Z.pow (Z.of_int 10) n in
  let shared = [
    "binders", A.Quantifier (A.Forall_k, [int_s; bool_s], bool_s,
                             disjunction (binary V.op_eq "=" (var 1 int_s) x) (var 0 bool_s)),
      "forall (#b0:Int, #b1:Bool). #b0 = x or #b1";
    "negated binder", negation (A.Quantifier (A.Exists_k, [int_s], bool_s,
      app ">" [int_s; int_s] bool_s (Some V.op_arith_gt) [var 0 int_s; numeral Z.zero Z.one int_s])),
      "not (exists (#b0:Int). #b0 > 0)";
    "rational summand", app "+" [int_s; real_s] real_s (Some V.op_arith_add) [x; numeral (Z.of_int (-7)) (Z.of_int 3) real_s],
      "x + -7/3";
    "negative factor", binary V.op_arith_mul "*" x (numeral (Z.of_int (-5)) Z.one int_s), "x * -5";
    "negated negative numeral", app "-" [int_s] int_s (Some V.op_arith_sub) [numeral (Z.of_int (-5)) Z.one int_s], "-(-5)";
    "64-character numeral", numeral (ten 63) Z.one int_s, Z.to_string (ten 63);
    "65-character numeral", numeral (ten 64) Z.one int_s, "...:Int";
    "65-character negative numeral", numeral (Z.neg (ten 63)) Z.one int_s, "...:Int";
    "unbound variable", var 3 int_s, "#3";
    "quoted name", constant "decl!2:a b" int_s, "|a b|";
    "long name", constant ("decl!9:" ^ String.make 300 'a') int_s, "|" ^ String.make 256 'a' ^ "...|";
    "uninterpreted keyword", constant "decl!4:or" bool_s, "|or|";
    "non-numeric id", constant "decl!x:y" int_s, "|decl!x:y|";
    "binder sorts", A.Quantifier (A.Lambda_k, [A.ArraySort ([int_s], bool_s); A.BaseSort "sort!5:T"],
                                  A.ArraySort ([A.ArraySort ([int_s], bool_s); A.BaseSort "sort!5:T"], A.ArraySort ([int_s], bool_s)),
                                  var 1 (A.ArraySort ([int_s], bool_s))),
      "lambda (#b0:Array[Int; Bool], #b1:T). #b0";
    "uninterpreted application", app "decl!7:f" [int_s; int_s] int_s None [x; numeral Z.one Z.one int_s], "f(x, 1)";
    "argument limit", app "decl!7:f" (List.init 33 (fun _ -> int_s)) int_s None (List.init 33 (fun _ -> x)), "...:Int"] in
  List.iter (fun (label, value, expected) ->
      let actual = Z3_Native_Cli.pretty_expr value in
      require (actual = expected) ("pretty " ^ label ^ ": " ^ actual ^ "; expected: " ^ expected)) shared;
  let deep = ref p in
  for _ = 1 to 13 do deep := negation !deep done;
  let expected = ref "not ...:Bool" in
  for _ = 1 to 11 do expected := "not (" ^ !expected ^ ")" done;
  require (Z3_Native_Cli.pretty_expr !deep = !expected) "pretty depth limit";
  List.iter (fun (label, judgment, expected) ->
      let actual = Z3_Native_Cli.pretty_judgment judgment in
      require (actual = expected) ("pretty " ^ label ^ ": " ^ actual ^ "; expected: " ^ expected))
    ["equality judgment", US.Equal (x, binary V.op_arith_add "+" x (numeral Z.one Z.one int_s)), "x = x + 1";
     "observational judgment", US.Observational (p, disjunction p q), "p ~ (p or q)";
     "holds judgment", US.Holds (disjunction p q), "p or q"]

let native_lp_certificates () =
  let assertions, proof = unsat
      "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
       (assert (= (+ x (* 2 y)) 0))(assert (= (+ x (* 2 z)) 1))" in
  let st = B.marshal_expressions (B.empty_state ()) assertions in
  let st = B.marshal_proof_jobs st [B.VisitProof proof] in
  let visited = Hashtbl.create 32 in
  let contexts = ref [] in
  let rec collect = function
    | [] -> ()
    | p :: rest ->
        let id = N.ast_id p in
        if Hashtbl.mem visited id then collect rest else begin
          Hashtbl.add visited id ();
          let view = N.view_proof p in
          (match view.lp_data with
           | Some ("lp-context", ps) -> contexts := (p, ps) :: !contexts
           | _ -> ());
          collect (view.premises @ rest)
        end
  in
  collect [proof];
  require (!contexts <> []) "native LP context parameters were hidden";
  List.iter (fun (p, parameters) ->
      let raw = B.marshal_parameters st parameters in
      let certificate = match C.decode raw with
        | Some value -> value | None -> failwith "authentic LP context failed to decode" in
      require (Z3_Proof_Index.index_get st.lp_certificates (N.ast_id p) = Some certificate)
        "decoded certificate was not cached with its native context";
      require (certificate.variables <> [] && certificate.steps <> [])
        "native LP certificate lost its variables or steps";
      let reject raw message = require (C.decode raw = None) message in
      reject (C.Rational (Z.of_int 2, Z.one) :: List.tl raw) "unknown LP version was accepted";
      reject (C.Rational (Z.one, Z.zero) :: List.tl raw) "zero denominator was accepted";
      reject (C.Rational (Z.one, Z.minus_one) :: List.tl raw) "negative denominator was accepted";
      reject (raw @ [C.Rational (Z.zero, Z.one)]) "trailing LP parameters were accepted";
      reject (List.rev (List.tl (List.rev raw))) "truncated LP context was accepted";
      let bad_root = List.rev (C.Rational (Z.of_string "4294967295", Z.one) ::
                               List.tl (List.rev raw)) in
      reject bad_root "out-of-range LP root was accepted";
      let bad_sort = List.map (function
          | C.Expression _ -> C.Expression Z3_Proof_Clause.true_expr
          | p -> p) raw in
      reject bad_sort "non-arithmetic LP variable was accepted";
      let invalid_count = match raw with
        | version :: _ :: rest ->
            version :: C.Rational (Z.of_string "4294967295", Z.one) :: rest
        | _ -> failwith "missing LP header" in
      reject invalid_count "unbounded LP count was accepted";
      List.iteri (fun index step ->
          require (not (C.step_refs (Z.of_int (List.length certificate.variables))
              (Z.of_int (List.length certificate.monomials)) (Z.of_int index)
              { step with C.premises = [Z.of_int index, (Z.one, Z.one)] }))
            "forward LP premise was accepted") certificate.steps;
      let first = List.hd certificate.steps in
      let nv = Z.of_int (List.length certificate.variables) in
      let nm = Z.of_int (List.length certificate.monomials) in
      let index = Z.of_int (List.length certificate.steps) in
      let lattice = { first with C.rule = C.IntegerLattice; pivot = Some Z.zero;
                                 source = None; bounds = [] } in
      require (C.step_refs nv nm index lattice)
        "lattice step required the unused monomial source field";
      let bounds:C.column_bounds list = [{ C.bound_column = Z.zero; lower = Some Z.zero; upper = None }] in
      require (not (C.step_refs nv nm index { lattice with C.bounds = bounds; premises = [] }))
        "LP bound index was treated as a global step rather than a premise position")
    !contexts;
  require (C.read_uint [C.Rational (Z.minus_one, Z.one)] = None)
    "negative LP index was accepted";
  require (C.read_uint [C.Rational (Z.one, Z.of_int 2)] = None)
    "fractional LP index was accepted";
  require (C.read_uint [C.Rational (Z.of_string "4294967296", Z.one)] = None)
    "overflowing LP index was accepted"

let lp_parameter_walks () =
  let c = context () in
  let a0, a1 = match parse c "(declare-const p Bool)(declare-const q Bool)(assert p)(assert (not q))" with
    | [a0; a1] -> a0, a1 | _ -> failwith "unexpected LP parameter fixture" in
  let st = B.marshal_expressions (B.empty_state ()) [a0; a1] in
  let e0 = B.cached_expression st a0 and e1 = B.cached_expression st a1 in
  let z = Z.of_int and big = Z.of_string "123456789012345678901234567890" in
  let parameter i =
    if i mod 6 = 0 then N.ParameterExpression (if i mod 12 = 0 then a0 else a1)
    else if i mod 6 = 3 then N.ParameterUnsupported
    else if i mod 6 = 5 then N.ParameterRational (big, z (-(i mod 7)))
    else N.ParameterRational (z (i - 40), z (1 + i mod 4)) in
  let raw i =
    if i mod 6 = 0 then C.Expression (if i mod 12 = 0 then e0 else e1)
    else if i mod 6 = 3 then C.Unsupported
    else if i mod 6 = 5 then C.Rational (big, z (-(i mod 7)))
    else C.Rational (z (i - 40), z (1 + i mod 4)) in
  require (B.marshal_parameters st [] = []) "empty LP parameter list changed";
  require (B.parameter_expressions [] = []) "empty LP parameter list has expressions";
  let small = [N.ParameterRational (z (-3), z 4); N.ParameterExpression a0; N.ParameterUnsupported;
               N.ParameterExpression a1; N.ParameterRational (big, z (-2));
               N.ParameterRational (z 0, z 0); N.ParameterExpression a0] in
  require (B.marshal_parameters st small =
           [C.Rational (z (-3), z 4); C.Expression e0; C.Unsupported; C.Expression e1;
            C.Rational (big, z (-2)); C.Rational (z 0, z 0); C.Expression e0])
    "small LP parameter list lost its kinds, contents or order";
  let ids xs = List.map N.ast_id xs in
  require (ids (B.parameter_expressions small) = ids [a0; a1; a0])
    "small LP parameter list lost its expressions or their order";
  let count = 200000 in
  let mixed = List.init count parameter in
  let marshaled = B.marshal_parameters st mixed in
  require (List.length marshaled = count) "mixed LP parameter list changed its length";
  List.iteri (fun i r -> require (r = raw i) "mixed LP parameter list changed a parameter") marshaled;
  let expression_ids n = List.init n (fun j -> N.ast_id (if j mod 2 = 0 then a0 else a1)) in
  require (ids (B.parameter_expressions mixed) = expression_ids ((count + 5) / 6))
    "mixed LP parameter list lost its expressions or their order";
  let dense = List.init 400000 (fun j -> N.ParameterExpression (if j mod 2 = 0 then a0 else a1)) in
  require (ids (B.parameter_expressions dense) = expression_ids 400000)
    "expression-only LP parameter list lost its expressions or their order";
  let only_first = B.marshal_expressions (B.empty_state ()) [a0] in
  let unmarshaled st ps = match B.marshal_parameters st ps with
    | _ -> false
    | exception N.Error message -> message = "Native expression dependency was not marshaled" in
  require (unmarshaled (B.empty_state ()) [N.ParameterRational (z 1, z 1); N.ParameterExpression a0])
    "an unmarshaled LP expression parameter was accepted";
  require (unmarshaled only_first [N.ParameterExpression a0; N.ParameterExpression a1])
    "a later unmarshaled LP expression parameter was accepted";
  require (unmarshaled only_first (List.init 100000 (fun _ -> N.ParameterExpression a0) @
                                   [N.ParameterExpression a1]))
    "an unmarshaled LP expression parameter after a long prefix was accepted"

let cached_definition_expansion () =
  let module D = Z3_Definition_Syntax in
  let bool_sort = (A.SortApp (A.BoolSymbol, [])) in
  let declaration name = {
    A.decl_name = name; domain = []; range = bool_sort;
    interp = None; int_params = [];
  } in
  let p_decl = declaration "p" and marker = declaration "defined" in
  let p = A.App (p_decl, []) and named = A.App (marker, []) in
  let conjunction = {
    A.decl_name = "and"; domain = [bool_sort; bool_sort]; range = bool_sort;
    interp = Some Z3_Ast_Tags.op_and; int_params = [];
  } in
  let defs = [{ D.symbol = marker; variables = []; body = p }] in
  let hashes = List.init 128 (fun index ->
    let leaf = A.App (declaration ("leaf" ^ string_of_int index), []) in
    Z3_Native_Cli.assertion_hash (US.Holds (A.App (conjunction, [p; leaf])))) in
  require (List.length (List.sort_uniq Z.compare hashes) >= 64)
    "production hashing collapsed distinct children below a common connective";
  let shared depth leaf =
    let result = ref leaf in
    for _ = 1 to depth do result := A.App (conjunction, [!result; !result]) done;
    !result in
  let check_sharing depth expression =
    let current = ref expression in
    for _ = 1 to depth do
      match !current with
      | A.App (_, [left; right]) ->
          require (left == right) "definition expansion destroyed expression DAG sharing";
          current := left
      | _ -> failwith "expanded DAG lost a conjunction"
    done;
    require (!current = p) "definition expansion produced the wrong leaf" in
  List.iter (fun hash ->
    List.iter (fun fuel ->
      let source = shared 5 named in
      require (D.memoized_expand hash fuel defs source = D.expand fuel defs source)
        "cached expansion differs from its reference")
      [Z.zero; Z.one; Z.of_int 3];
    let source = shared 30 p in
    let transform = D.memoized_expander hash in
    let binder = {
      US.binder_name = "refl"; binder_formula = source;
      binder_premises = []; binder_sorts = None;
    } in
    let rule = US.QuantifierIntroduction {
      US.binder_entries = [binder]; binder_root = Z.zero;
    } in
    (match Z3_Document_Preparation.expand_rule_using transform defs rule with
     | Some (US.QuantifierIntroduction { US.binder_entries = [entry]; _ }) ->
         require (entry.US.binder_formula == source)
           "binder definition expansion destroyed expression DAG sharing"
     | _ -> failwith "binder definition expansion failed");
    let entry = { PS.rule = rule; formula = p; premise_ids = [] } in
    require (Z3_Document_Preparation.collect_skolems_using transform defs [] [entry] = Some [])
      "Skolem collection bypassed shared binder expansion";
    require (Prims.([source] = [source]))
      "runtime equality failed below distinct expression wrappers";
    require (Prims.([source] <> [shared 30 named]))
      "runtime equality confused different shared expressions";
    (match D.memoized_expand hash Z.one defs source with
     | Some result -> require (result == source) "unchanged expression DAG was rebuilt"
     | None -> failwith "unchanged definition expansion failed");
    (match D.memoized_expand hash Z.one defs (shared 30 named) with
     | Some result -> check_sharing 30 result
     | None -> failwith "shared definition expansion failed");
    let (failed, _), cache = D.expand_cached hash Z.zero defs named Z3_Proof_Index.Empty in
    require (failed = None) "zero-fuel definition expansion succeeded";
    let (success, _), cache = D.expand_cached hash Z.one defs named cache in
    require (success = Some p) "a cached fuel failure poisoned a later expansion";
    let (failed, _), _ = D.expand_cached hash Z.zero defs named cache in
    require (failed = None) "cached expansion reused a result with insufficient fuel";
    let cyclic = [{ D.symbol = marker; variables = []; body = named }] in
    require (D.memoized_expand hash (Z.of_int 3) cyclic named = None)
      "cached expansion accepted a cyclic definition";
    let malformed = [{ D.symbol = marker; variables = []; body = A.Var (Z.zero, bool_sort) }] in
    require (D.memoized_expand hash Z.one malformed named = None)
      "cached expansion accepted an unbound substitution";
    let function_decl = { marker with A.domain = [bool_sort] } in
    let body = A.Quantifier (A.Forall_k, [bool_sort], bool_sort, A.Var (Z.one, bool_sort)) in
    let parameterized = [{ D.symbol = function_decl; variables = [Z.zero]; body }] in
    let application = A.App (function_decl, [A.Var (Z.zero, bool_sort)]) in
    require (D.memoized_expand hash Z.one parameterized application =
             D.expand Z.one parameterized application)
      "cached expansion changed capture-avoiding substitution")
    [(fun _ -> Z.zero); (fun _ -> Z.of_int 65521);
     (fun value -> Z.of_int (Hashtbl.hash value));
     (fun (_, expression) -> Z3_Native_Cli.assertion_hash (US.Holds expression))]

let ordered_congruence_matching () =
  let atom name = A.App ({
    A.decl_name = name; domain = []; range = (A.SortApp (A.BoolSymbol, []));
    interp = None; int_params = [];
  }, []) in
  let x, y, z = atom "x", atom "y", atom "z" in
  List.iter (fun relation ->
    List.iter (fun (left, right, facts, expected) ->
      require (US.fast_arguments_match relation left right facts = expected)
        "congruence fast path accepted a missing or reversed argument";
      require (US.fast_arguments_match relation left right facts =
               US.arguments_match relation left right facts)
        "congruence fast path changed matching semantics")
      [([x; y; z], [y; z; z], [US.Equal (x, y); US.Equal (y, z)], true);
       ([x; y; z], [y; z; z], [US.Equal (y, z); US.Equal (x, y)], true);
       ([x; y], [y; z], [US.Equal (x, y)], false);
       ([x], [y], [US.Equal (y, x)], false);
       ([x], [], [], false);
       ([x], [x], [], true)])
    [US.Equality; US.Observation]

let readable_conditions () =
  let module R = Z3_Native_Cli.Readable in
  let z = Z.of_int in
  let base name = fixture_sort name in
  let int_sort = base "Int" and bool_sort = base "Bool" and real_sort = base "Real" in
  let bv8 = base "BV8" and bv32 = base "BV32" in
  let declaration ?interp ?(params = []) name domain range =
    { A.decl_name = name; domain; range; interp; int_params = params } in
  let constant ?interp ?params name range = A.App (declaration ?interp ?params name [] range, []) in
  let numeral ?(range = int_sort) n d =
    constant ~interp:Z3_Ast_Tags.op_num_rational ~params:[n; d] "numeral" range in
  let bv_numeral width value =
    constant ~interp:Z3_Bv_Syntax.op_numeral ~params:[z width; value]
      "bv" (base (Printf.sprintf "BV%d" width)) in
  let text e = fst (R.judgment_text (US.Holds e)) in
  let expect label actual expected =
    require (actual = expected) (Printf.sprintf "%s: %S, expected %S" label actual expected) in
  let contains text needle =
    let n = String.length needle in
    let rec from i = i + n <= String.length text && (String.sub text i n = needle || from (i + 1)) in
    from 0 in
  (* values and sorts *)
  expect "integer numeral" (text (numeral (z 5) Z.one)) "holds(5)";
  expect "rational numeral" (text (numeral ~range:real_sort (z (-7)) (z 3))) "holds(-7/3:Real)";
  expect "integral real numeral" (text (numeral ~range:real_sort (z 2) Z.one)) "holds(2:Real)";
  expect "bit-vector numeral" (text (bv_numeral 8 (z 255))) "holds((_ bv255 8))";
  expect "wide bit-vector numeral"
    (text (bv_numeral 64 (Z.of_string "18446744073709551615")))
    "holds((_ bv18446744073709551615 64))";
  let extract = declaration ~interp:Z3_Bv_Syntax.op_extract ~params:[z 32; z 15; z 8] "extract" [bv32] bv8 in
  expect "extraction parameters" (text (A.App (extract, [A.Var (z 0, bv32)])))
    "holds((extract[32,15,8]:BV8 #0:BV32))";
  expect "multi-index array" (text (A.Var (z 0, A.ArraySort ([int_sort; int_sort], bool_sort))))
    "holds(#0:(Array Int Int Bool))";
  expect "nested array" (text (A.Var (z 1, A.ArraySort ([int_sort], A.ArraySort ([bv8], bool_sort)))))
    "holds(#1:(Array Int (Array BV8 Bool)))";
  let inner = A.Quantifier (A.Exists_k, [bv8], bool_sort, A.Var (z 1, int_sort)) in
  expect "nested binders"
    (text (A.Quantifier (A.Forall_k, [int_sort; A.ArraySort ([int_sort], bool_sort)], bool_sort, inner)))
    "holds((forall [Int (Array Int Bool)] (exists [BV8] #1:Int)))";
  expect "lambda"
    (text (A.Quantifier (A.Lambda_k, [int_sort], A.ArraySort ([int_sort], bool_sort), A.Var (z 0, int_sort))))
    "holds((lambda [Int] #0:Int))";
  (* identity: same-named declarations stay apart, datatype operations are not connectives *)
  let f7 = declaration "decl!7:f" [int_sort] int_sort and f9 = declaration "decl!9:f" [real_sort] int_sort in
  let x = constant "decl!3:x" int_sort and y = constant "decl!4:y" real_sort in
  expect "first same-named function" (text (A.App (f7, [x]))) "holds((f#7:Int x#3:Int))";
  expect "second same-named function" (text (A.App (f9, [y]))) "holds((f#9:Int y#4:Real))";
  expect "uninterpreted symbol without a native id" (text (constant "g" bool_sort)) "holds(g#-:Bool)";
  expect "user sort" (text (constant "decl!6:t" (base "sort!5:T"))) "holds(t#6:T#5)";
  let p = constant "decl!1:p" bool_sort and q = constant "decl!2:q" bool_sort in
  let conjunction = declaration ~interp:Z3_Ast_Tags.op_and "and" [bool_sort; bool_sort] bool_sort in
  expect "Boolean connective" (text (A.App (conjunction, [p; q]))) "holds((and p#1:Bool q#2:Bool))";
  let owner = base "sort!5:T" in
  let accessor = declaration ~interp:Z3_Datatype_Syntax.op_accessor ~params:[z 5; z 12; z 0] "and" [owner] bool_sort in
  expect "accessor named like a connective"
    (text (A.App (accessor, [constant "decl!6:t" owner]))) "holds((and@accessor[5,12,0]:Bool t#6:T#5))";
  expect "constructor named like a constant"
    (text (constant ~interp:Z3_Datatype_Syntax.op_constructor ~params:[z 5; z 13; z 0] "true" owner))
    "holds(true@constructor[5,13,0]:T#5)";
  (* names *)
  expect "Unicode name" (text (constant "decl!3:h\xc3\xa9llo \xe2\x98\x83" int_sort)) "holds(|h\xc3\xa9llo \xe2\x98\x83|#3:Int)";
  expect "bar, backslash and control bytes" (text (constant "decl!4:a|b\\c\n" int_sort))
    "holds(|a\\x7cb\\x5cc\\x0a|#4:Int)";
  expect "invalid UTF-8" (text (constant "decl!5:\xff\xc0\x80\xed\xa0\x80" int_sort))
    "holds(|\\xff\\xc0\\x80\\xed\\xa0\\x80|#5:Int)";
  expect "C1 control" (text (constant "decl!5:\xc2\x85" int_sort)) "holds(|\\xc2\\x85|#5:Int)";
  expect "empty name" (text (constant "" int_sort)) "holds(||#-:Int)";
  expect "name starting with a digit" (text (constant "1x" int_sort)) "holds(|1x|#-:Int)";
  expect "long name" (text (constant ("decl!1:" ^ String.make 300 'a') int_sort))
    ("holds(|" ^ String.make 96 'a' ^ "...<204 more bytes>|#1:Int)");
  (* numerals are checked against 10^100 before they are converted *)
  let nines = String.make 100 '9' in
  expect "100-digit numeral" (text (numeral (Z.of_string nines) Z.one)) ("holds(" ^ nines ^ ")");
  expect "negative 100-digit numeral" (text (numeral (Z.neg (Z.of_string nines)) Z.one)) ("holds(-" ^ nines ^ ")");
  expect "101-digit numeral" (text (numeral (Z.pow (z 10) 100) Z.one))
    "holds(<+huge integer: more than 100 digits omitted>)";
  expect "negative huge numeral" (text (numeral (Z.neg (Z.pow (z 10) 400)) Z.one))
    "holds(<-huge integer: more than 100 digits omitted>)";
  let started = Sys.time () in
  expect "million-bit numeral" (text (numeral (Z.shift_left Z.one 4_000_000) (z 3)))
    "holds(<+huge integer: more than 100 digits omitted>/3)";
  require (Sys.time () -. started < 5.0) "a huge numeral was converted before the size check";
  (* malformed metadata is shown as reflected, never repaired *)
  expect "rational without a denominator"
    (text (constant ~interp:Z3_Ast_Tags.op_num_rational ~params:[z 5] "5" int_sort)) "holds(|5|[5]:Int)";
  expect "bit-vector numeral without a value"
    (text (constant ~interp:Z3_Bv_Syntax.op_numeral ~params:[z 8] "bv" bv8)) "holds(bv[8]:BV8)";
  expect "bit-vector numeral with an extra parameter"
    (text (constant ~interp:Z3_Bv_Syntax.op_numeral ~params:[z 8; z 255; z 1] "bv" bv8)) "holds(bv[8,255,1]:BV8)";
  expect "unknown interpretation" (text (constant ~interp:(z 999) "weird" bool_sort)) "holds(weird)";
  expect "parameter limit" (text (constant ~params:(List.init 40 z) "decl!1:p" bool_sort))
    ("holds(p#1[" ^ String.concat "," (List.init 16 string_of_int) ^ ",<24 more>]:Bool)");
  (* limits leave explicit markers and stay cheap *)
  let negation = declaration ~interp:Z3_Ast_Tags.op_not "not" [bool_sort] bool_sort in
  let deep = ref p in
  for _ = 1 to 200_000 do deep := A.App (negation, [!deep]) done;
  let rendered, cut = R.judgment_text (US.Holds !deep) in
  require (cut && contains rendered "<...depth>" && String.length rendered < 400) "deep expression was not cut";
  let pair = declaration "decl!8:g" [int_sort; int_sort] int_sort in
  let dag = ref x in
  for _ = 1 to 100 do dag := A.App (pair, [!dag; !dag]) done;
  let started = Sys.time () in
  let rendered, cut = R.judgment_text (US.Holds !dag) in
  require (Sys.time () -. started < 5.0) "a shared DAG was expanded";
  require (cut && String.length rendered <= R.max_chars + 16) "shared DAG output was not bounded";
  let rendered, cut =
    R.judgment_text (US.Holds (A.App (declaration "decl!8:h" [] int_sort, List.init 5000 (fun _ -> numeral (z 5) Z.one)))) in
  require (cut && contains rendered "<...nodes>") "node limit left no marker";
  let rendered, cut =
    R.judgment_text (US.Holds (A.Var (z 0, A.ArraySort (List.init 3000 (fun _ -> int_sort), bool_sort)))) in
  require (cut && contains rendered "<...chars>" && String.length rendered <= R.max_chars + 16)
    "character limit left no marker";
  let nested = ref bool_sort in
  for _ = 1 to 100 do nested := A.ArraySort ([int_sort], !nested) done;
  let rendered, cut = R.judgment_text (US.Holds (A.Var (z 0, !nested))) in
  require (cut && contains rendered "<...depth>") "sort depth limit left no marker";
  (* the report: node index, premise ids, truncation, and no unrelated premises *)
  let five = numeral (z 5) Z.one in
  let conclusion = A.App (declaration ~interp:Z3_Ast_Tags.op_eq "=" [int_sort; int_sort] bool_sort, [x; five]) in
  let leaf = { PS.rule = US.Unverified "th-lemma"; formula = conclusion; premise_ids = [z 31; z 77] } in
  let doc = { PS.declarations = []; expressions = []; assertions = []; entries = [leaf; leaf]; root = z 1 } in
  let obligation ?(rule = leaf.PS.rule) ?(index = 1) ?(count = 2) conclusion =
    { PS.obligation_index = z index; obligation_rule = rule; obligation_conclusion = conclusion;
      obligation_premises = [US.Holds p; US.Equal (x, x)]; obligation_source = leaf.PS.formula;
      obligation_count = z count } in
  let checked ?(document = doc) obligations =
    R.report_text 3 "PARTIAL 2" document (PS.DocumentChecked (z 2, obligations)) in
  expect "checked report" (checked [obligation (US.Holds conclusion)])
    ("readable\tquery=3\tverdict=PARTIAL 2\tpending=2\tfamilies=1\tshown=1\n\
      readable\tfamily=1/1\trule=th-lemma\tcount=2\tmembers=1\tnode=1\tnode-pending=2\n\
     \  node 1: premises: #31 #77\n\
     \  premise #31: holds(p#1:Bool)\n\
     \  premise #77: equal(x#3:Int, x#3:Int)\n\
     \  conclusion: holds((= x#3:Int 5))\n\
     \  source formula: same as conclusion\n\
      readable\tend\tquery=3\n");
  let differing = checked [obligation (US.Equal (x, five))] in
  require (contains differing "  conclusion: equal(x#3:Int, 5)\n  source formula: holds((= x#3:Int 5))\n")
    "a differing source formula was hidden";
  let unmatched = checked [obligation ~rule:(US.Unverified "other") (US.Holds conclusion)] in
  require (contains unmatched
             "  node 1: no source-node mapping (the document entry at this index has another rule or premise count): premise ids unavailable\n  premise [0]: holds(p#1:Bool)\n")
    "premises were attached to a node of another rule";
  require (not (contains unmatched "#31") && not (contains unmatched "#77")) "unrelated premise ids were shown";
  let miscounted = checked [{ (obligation (US.Holds conclusion)) with PS.obligation_premises = [US.Holds p] }] in
  require (contains miscounted "no source-node mapping (the document entry at this index has another rule or premise count)" &&
           not (contains miscounted "#31"))
    "premises were attached to a node with another premise count";
  require (contains (checked [obligation ~index:9 (US.Holds conclusion)])
             "  node 9: no source-node mapping (no document entry at this index): premise ids unavailable\n")
    "an obligation without a document entry got premise ids";
  require (contains (R.report_text 7 "REJECT" doc (PS.DocumentRejected (PS.MissingPremise, Some (z 9), None)))
             "  node 9: no source-node mapping (no document entry at this index)\n")
    "a rejection without a document entry claimed premises";
  let numbered = List.init 25 (fun i ->
      obligation ~rule:(US.Unverified (Printf.sprintf "rule-%02d" i)) ~index:0 ~count:(i + 1) (US.Holds conclusion)) in
  let limited = checked numbered in
  require (contains limited "pending=2\tfamilies=25\tshown=20\n" &&
           contains limited "readable\tomitted\tfamilies=5\treason=family-limit\n" &&
           contains limited "readable\tfamily=20/25\trule=rule-05\tcount=6\t" &&
           not (contains limited "rule=rule-04\t"))
    "family limit";
  let heavy = A.App (declaration "decl!8:h" [] int_sort, List.init 600 (fun _ -> x)) in
  let big_premises = List.init 8 (fun _ -> US.Holds heavy) in
  let big = List.init 6 (fun i ->
      { (obligation ~rule:(US.Unverified (Printf.sprintf "big-%d" i)) (US.Holds heavy)) with
        PS.obligation_premises = big_premises; obligation_source = heavy }) in
  let sized = checked big in
  require (String.length sized < R.max_report_chars + 200 &&
           contains sized "readable\tomitted\treason=report-size\nreadable\tend\tquery=3\n")
    "report size limit";
  expect "rejected report"
    (R.report_text 4 "REJECT" doc (PS.DocumentRejected (PS.ProofEntry, Some (z 1), Some conclusion)))
    ("readable\tquery=4\tverdict=REJECT\tstage=proof-entry\tindex=1\n\
     \  node 1: rule=th-lemma premises: #31 #77\n\
     \  source formula: holds((= x#3:Int 5))\n\
      readable\tend\tquery=4\n");
  expect "rejected report without a node"
    (R.report_text 5 "REJECT" doc (PS.DocumentRejected (PS.MissingRoot, None, None)))
    ("readable\tquery=5\tverdict=REJECT\tstage=missing-root\tindex=-\n\
     \  source formula: none reported\n\
      readable\tend\tquery=5\n");
  require (not (contains (R.report_text 6 "REJECT" doc (PS.DocumentRejected (PS.OpenRoot, Some (z 1), None))) "  node "))
    "a root-stage rejection claimed a proof node"

(* The printer reads a finished diagnostic. On one fixed proof document: the check and diagnose results and the machine rows are the same
   before and after readable output is rendered, neither the document nor the diagnostic is modified, and rendering performs no
   checking. The CLI driver gives the same verdict, summary and machine rows
   with and without --readable on the same native proof, and the readable records only extend them. *)
let readable_same_proof () =
  let module R = Z3_Native_Cli.Readable in
  let capture_stderr f =
    let path = Filename.temp_file "readable" ".stderr" in
    let fd = Unix.openfile path [Unix.O_WRONLY; Unix.O_TRUNC] 0o600 in
    let saved = Unix.dup Unix.stderr in
    flush stderr;
    Unix.dup2 fd Unix.stderr;
    Fun.protect ~finally:(fun () -> flush stderr; Unix.dup2 saved Unix.stderr; Unix.close saved; Unix.close fd) f;
    let text = In_channel.with_open_bin path In_channel.input_all in
    Sys.remove path;
    text in
  let contains text needle =
    let n = String.length needle in
    let rec from i = i + n <= String.length text && (String.sub text i n = needle || from (i + 1)) in
    from 0 in
  (* A chain of asserted equalities under a nonlinear conflict leaves a pending theory lemma. *)
  let declarations = String.concat "" (List.init 21 (fun i -> Printf.sprintf "(declare-const x%d Real)" i)) in
  let chain = String.concat "" (List.init 20 (fun i -> Printf.sprintf "(assert (= x%d x%d))" i (i + 1))) in
  let assertions, proof = unsat (declarations ^ chain ^ "(assert (= (* x20 x20) 2))(assert (= (* x0 x0 x0) 3))") in
  let doc, schema = B.marshal_with_datatypes assertions proof in
  require (schema.Z3_Datatype_Signature.cases = []) "expected a non-datatype document";
  let document_bytes () = Marshal.to_string doc [] in
  let before = document_bytes () in
  let result, diagnostic = SP.check_document_epsilon_diagnosed schema doc in
  let pending = match diagnostic with
    | PS.DocumentChecked (n, _ :: _) -> n
    | _ -> failwith "expected pending obligations" in
  require (result = Some pending) "the diagnosed result disagrees with the diagnostic";
  let rows_before = capture_stderr (fun () -> Z3_Native_Cli.report_diagnostics diagnostic result) in
  require (contains rows_before "obligation\tth-lemma\t") "no machine row for the pending theory lemma";
  let diagnostic_bytes = Marshal.to_string diagnostic [] in
  let text = R.report_text 1 (Z3_Native_Cli.result_text result) doc diagnostic in
  require (contains text "readable\tquery=1\tverdict=PARTIAL ") "no readable block for the pending proof";
  require (document_bytes () = before) "rendering changed the proof document";
  require (Marshal.to_string diagnostic [] = diagnostic_bytes) "rendering changed the diagnostic";
  require (R.report_text 1 (Z3_Native_Cli.result_text result) doc diagnostic = text)
    "the readable block is not a function of the diagnostic";
  require (capture_stderr (fun () -> Z3_Native_Cli.report_diagnostics diagnostic result) = rows_before)
    "the machine rows changed after rendering";
  let result', diagnostic' = SP.check_document_epsilon_diagnosed schema doc in
  require (result' = result && diagnostic' = diagnostic) "the check result changed after rendering";
  require (SP.check_document_epsilon schema doc = result) "diagnosed and plain verdicts differ";
  (* the driver on the same native proof, with and without readable output *)
  let run readable =
    let outcome = ref (None, "") in
    let stderr_text = capture_stderr (fun () ->
        outcome := Z3_Native_Cli.check_proof false true readable 1 false 0.0 0.0 assertions proof) in
    !outcome, stderr_text in
  let (plain_result, plain_summary), plain_stderr = run false in
  let (readable_result, readable_summary), readable_stderr = run true in
  let untimed summary = String.concat " " (List.filteri (fun i _ -> i >= 3) (String.split_on_char ' ' summary)) in
  require (plain_result = result && readable_result = result) "the driver verdict differs from the document check";
  require (untimed plain_summary = untimed readable_summary) "--readable changed the driver summary";
  require (plain_stderr = rows_before) "the driver's machine rows differ from the diagnostic rows";
  require (String.starts_with ~prefix:plain_stderr readable_stderr &&
           String.starts_with ~prefix:"readable\tquery=1\t"
             (String.sub readable_stderr (String.length plain_stderr) (String.length readable_stderr - String.length plain_stderr)))
    "the readable records do not simply extend the machine rows";
  require (Marshal.to_string (fst (B.marshal_with_datatypes assertions proof)) [] = before)
    "the proof document changed after the driver rendered it"

(* Cases the golden renders of readable_conditions do not reach: bit-vector values as the checker reflected them (encoded signed,
   malformed, wider than a machine word), wide extractions, malformed decl!/sort! identities, and the report branches that bound
   premises or name a stage. Expectations come from the printer's contract, not from observed output: what the checker saw is shown
   verbatim (never re-encoded, repaired or reduced), an unmatched native identity is a plain quoted name, and every limit leaves a
   marker. tests.cpp repeats each expectation for the Cherry printer. *)
let readable_edge_cases () =
  let module R = Z3_Native_Cli.Readable in
  let z = Z.of_int in
  let base name = fixture_sort name in
  let int_sort = base "Int" and bool_sort = base "Bool" in
  let declaration ?interp ?(params = []) name domain range =
    { A.decl_name = name; domain; range; interp; int_params = params } in
  let constant ?interp ?params name range = A.App (declaration ?interp ?params name [] range, []) in
  let bv_numeral width value =
    constant ~interp:Z3_Bv_Syntax.op_numeral ~params:[z width; value] "bv" (base (Printf.sprintf "BV%d" width)) in
  let text e = fst (R.judgment_text (US.Holds e)) in
  let expect label actual expected =
    require (actual = expected) (Printf.sprintf "%s: %S, expected %S" label actual expected) in
  let lines rows = String.concat "\n" rows ^ "\n" in
  let huge sign = Printf.sprintf "<%shuge integer: more than 100 digits omitted>" sign in
  let contains text needle =
    let n = String.length needle in
    let rec from i = i + n <= String.length text && (String.sub text i n = needle || from (i + 1)) in
    from 0 in
  (* bit-vector values: encoded two's complement, negative or out of range as reflected, wide, beyond the digit limit *)
  expect "minimum signed value, as encoded" (text (bv_numeral 8 (z 128))) "holds((_ bv128 8))";
  expect "negative value is not re-encoded" (text (bv_numeral 8 (z (-1)))) "holds((_ bv-1 8))";
  expect "value beyond the width is not reduced" (text (bv_numeral 8 (z 256))) "holds((_ bv256 8))";
  expect "zero width" (text (bv_numeral 0 Z.zero)) "holds((_ bv0 0))";
  let ones_256 = Z.pred (Z.shift_left Z.one 256) in
  expect "256-bit all ones" (text (bv_numeral 256 ones_256)) ("holds((_ bv" ^ Z.to_string ones_256 ^ " 256))");
  expect "value of 100 digits" (text (bv_numeral 333 (Z.pow (z 10) 99)))
    ("holds((_ bv1" ^ String.make 99 '0' ^ " 333))");
  expect "value of 101 digits" (text (bv_numeral 333 (Z.pow (z 10) 100))) ("holds((_ bv" ^ huge "+" ^ " 333))");
  expect "512-bit value beyond the digit limit" (text (bv_numeral 512 (Z.shift_left Z.one 511)))
    ("holds((_ bv" ^ huge "+" ^ " 512))");
  expect "negative 512-bit value beyond the digit limit"
    (text (bv_numeral 512 (Z.neg (Z.shift_left Z.one 511)))) ("holds((_ bv" ^ huge "-" ^ " 512))");
  expect "width beyond the digit limit"
    (text (constant ~interp:Z3_Bv_Syntax.op_numeral ~params:[Z.pow (z 10) 150; z 5] "bv" (base "BV0")))
    ("holds((_ bv5 " ^ huge "+" ^ "))");
  let wide_sort n = A.SortApp (A.BvSymbol (Z.mul (z n) (Z.pow (z 10) 150)), []) in
  require (not (Z3_Native_Cli.Readable.same_sort (wide_sort 1) (wide_sort 2)))
    "truncated sort parameters compared equal";
  expect "sort parameter beyond the digit limit" (text (A.Var (Z.zero, wide_sort 1)))
    ("holds(#0:BV" ^ huge "+" ^ ")");
  (* wide extractions: widths and bounds are shown as reflected, even beyond a machine word, with the range they give *)
  let bv256 = base "BV256" and bv128 = base "BV128" and bv101 = base "BV101" in
  let extract params domain range = declaration ~interp:Z3_Bv_Syntax.op_extract ~params "extract" [domain] range in
  expect "wide extraction" (text (A.App (extract [z 256; z 200; z 100] bv256 bv101, [A.Var (z 0, bv256)])))
    "holds((extract[256,200,100]:BV101 #0:BV256))";
  expect "extraction of a wide numeral"
    (text (A.App (extract [z 256; z 255; z 128] bv256 bv128, [bv_numeral 256 ones_256])))
    ("holds((extract[256,255,128]:BV128 (_ bv" ^ Z.to_string ones_256 ^ " 256)))");
  expect "extraction bound beyond a machine word"
    (text (A.App (extract [z 256; Z.of_string "18446744073709551621"; z 100] bv256 bv101, [A.Var (z 0, bv256)])))
    "holds((extract[256,18446744073709551621,100]:BV101 #0:BV256))";
  (* declaration identities: only "decl!DIGITS:NAME" (at most 20 digits) is a native identity; any other name is kept quoted, with no id *)
  List.iter (fun (name, shown) ->
      expect ("declaration " ^ String.escaped name) (text (constant name int_sort)) ("holds(" ^ shown ^ ":Int)"))
    ["decl!", "decl!#-"; "decl!:x", "|decl!:x|#-"; "decl!abc:x", "|decl!abc:x|#-"; "decl!12", "decl!12#-";
     "decl!12:", "||#12"; "decl!7:f:g", "|f:g|#7"; "decl!7:decl!8:x", "|decl!8:x|#7"; "decl!007:x", "x#007";
     "Decl!3:x", "|Decl!3:x|#-"; "sort!3:x", "|sort!3:x|#-"; "decl!\xd9\xa3:x", "|decl!\xd9\xa3:x|#-";
     "decl!12345678901234567890:x", "x#12345678901234567890";
     "decl!123456789012345678901:x", "|decl!123456789012345678901:x|#-"];
  expect "interpreted head whose name looks like a native identity"
    (text (constant ~interp:(z 999) "decl!3:x" bool_sort)) "holds(|decl!3:x|)";
  let p = constant "decl!1:p" bool_sort and q = constant "decl!2:q" bool_sort in
  expect "uninterpreted function named like a connective, without a native id"
    (text (A.App (declaration "and" [bool_sort; bool_sort] bool_sort, [p; q])))
    "holds((and#-:Bool p#1:Bool q#2:Bool))";
  expect "uninterpreted function named like a connective, with a native id"
    (text (A.App (declaration "decl!5:and" [bool_sort; bool_sort] bool_sort, [p; q])))
    "holds((and#5:Bool p#1:Bool q#2:Bool))";
  (* sort identities follow the same rule with "sort!DIGITS:NAME" *)
  List.iter (fun (name, shown) ->
      expect ("sort " ^ String.escaped name) (text (A.Var (z 0, base name))) ("holds(#0:" ^ shown ^ ")"))
    ["sort!", "sort!"; "sort!:T", "|sort!:T|"; "sort!x:T", "|sort!x:T|"; "sort!5", "sort!5"; "sort!5:", "||#5";
     "sort!5:two words", "|two words|#5"; "sort!4:Int", "Int#4"; "sort!8:Bool", "Bool#8";
     "Sort!5:T", "|Sort!5:T|"; "decl!5:T", "|decl!5:T|"];
  expect "array sort over malformed and native sorts"
    (text (A.Var (z 0, A.ArraySort ([base "sort!x:T"; int_sort], base "sort!6:U"))))
    "holds(#0:(Array |sort!x:T| Int U#6))";
  (* The range of an interpreted head is printed after ':' unless it is Bool (connectives and predicates: an interpreted head without a
     range is Bool) or the sort of its first argument, which that argument prints: so the sort of an expression is always printed or
     follows from what is printed. A constant array needs it most: its domain sorts occur nowhere in its arguments, so without the
     range arrays over different domains read the same. *)
  let real_sort = base "Real" in
  let zero = constant ~interp:Z3_Ast_Tags.op_num_rational ~params:[Z.zero; Z.one] "numeral" int_sort in
  let truth = constant ~interp:Z3_Ast_Tags.op_true "true" bool_sort in
  let const_array domains element value =
    A.App (declaration ~interp:Z3_Ast_Tags.op_const_array "const" [element] (A.ArraySort (domains, element)), [value]) in
  let over_int = text (const_array [int_sort] int_sort zero) and over_real = text (const_array [real_sort] int_sort zero) in
  expect "constant array over Int" over_int "holds((const:(Array Int Int) 0))";
  expect "constant array over Real" over_real "holds((const:(Array Real Int) 0))";
  require (over_int <> over_real) "constant arrays over different domains read the same";
  expect "constant array over two domains" (text (const_array [int_sort; real_sort] bool_sort truth))
    "holds((const:(Array Int Real Bool) true))";
  expect "constant array of constant arrays"
    (text (const_array [int_sort] (A.ArraySort ([real_sort], bool_sort)) (const_array [real_sort] bool_sort truth)))
    "holds((const:(Array Int (Array Real Bool)) (const:(Array Real Bool) true)))";
  let arrays = A.ArraySort ([int_sort], int_sort) in
  let store_of array_argument =
    A.App (declaration ~interp:Z3_Ast_Tags.op_store "store" [arrays; int_sort; int_sort] arrays, [array_argument; zero; zero]) in
  expect "store takes the sort of its array argument" (text (store_of (A.Var (z 0, arrays)))) "holds((store #0:(Array Int Int) 0 0))";
  expect "store of a constant array" (text (store_of (const_array [int_sort] int_sort zero)))
    "holds((store (const:(Array Int Int) 0) 0 0))";
  expect "select shows its element sort"
    (text (A.App (declaration ~interp:Z3_Ast_Tags.op_select "select" [arrays; int_sort] int_sort, [A.Var (z 0, arrays); zero])))
    "holds((select:Int #0:(Array Int Int) 0))";
  (* operators that keep the sort of their first argument, predicates, and operators that change the sort *)
  let x_real = A.Var (z 1, real_sort) and y_int = A.Var (z 2, int_sort) and c_bool = A.Var (z 3, bool_sort) in
  let five_real = constant ~interp:Z3_Ast_Tags.op_num_rational ~params:[z 5; Z.one] "numeral" real_sort in
  let operator ?(params = []) name op domain range args = A.App (declaration ~interp:op ~params name domain range, args) in
  expect "sum keeps the sort of its first argument"
    (text (operator "+" Z3_Ast_Tags.op_arith_add [real_sort; real_sort] real_sort [x_real; five_real])) "holds((+ #1:Real 5:Real))";
  expect "sum of integers"
    (text (operator "+" Z3_Ast_Tags.op_arith_add [int_sort; int_sort] int_sort [zero; y_int])) "holds((+ 0 #2:Int))";
  expect "conversion to Real shows its range"
    (text (operator "to_real" Z3_Ast_Tags.op_to_real [int_sort] real_sort [y_int])) "holds((to_real:Real #2:Int))";
  expect "comparison is Bool"
    (text (operator "<=" Z3_Ast_Tags.op_arith_le [real_sort; real_sort] bool_sort [x_real; five_real])) "holds((<= #1:Real 5:Real))";
  expect "conditional over integers"
    (text (operator "ite" Z3_Ast_Tags.op_ite [bool_sort; int_sort; int_sort] int_sort [c_bool; zero; y_int]))
    "holds((ite:Int #3:Bool 0 #2:Int))";
  expect "conditional over Bool"
    (text (operator "ite" Z3_Ast_Tags.op_ite [bool_sort; bool_sort; bool_sort] bool_sort [c_bool; p; q]))
    "holds((ite #3:Bool p#1:Bool q#2:Bool))";
  let bv8 = base "BV8" and bv24 = base "BV24" and bv32 = base "BV32" in
  expect "bit-vector sum keeps the sort of its first argument"
    (text (operator ~params:[z 32] "bvadd" Z3_Bv_Syntax.op_add [bv32; bv32] bv32 [A.Var (z 0, bv32); A.Var (z 1, bv32)]))
    "holds((bvadd[32] #0:BV32 #1:BV32))";
  expect "concatenation shows its width"
    (text (operator ~params:[z 24; z 8] "concat" Z3_Bv_Syntax.op_concat [bv24; bv8] bv32 [A.Var (z 0, bv24); A.Var (z 1, bv8)]))
    "holds((concat[24,8]:BV32 #0:BV24 #1:BV8))";
  expect "zero extension shows its width"
    (text (operator ~params:[z 8; z 24] "zero_extend" Z3_Bv_Syntax.op_zero_extend [bv8] bv32 [A.Var (z 0, bv8)]))
    "holds((zero_extend[8,24]:BV32 #0:BV8))";
  expect "sign extension shows its width"
    (text (operator ~params:[z 8; z 24] "sign_extend" Z3_Bv_Syntax.op_sign_extend [bv8] bv32 [A.Var (z 0, bv8)]))
    "holds((sign_extend[8,24]:BV32 #0:BV8))";
  expect "repeat shows its input width and count"
    (text (operator ~params:[z 8; z 3] "repeat" Z3_Bv_Syntax.op_repeat [bv8] bv24 [A.Var (z 0, bv8)]))
    "holds((repeat[8,3]:BV24 #0:BV8))";
  expect "parameterized rotation shows its width and unsigned count"
    (text (operator ~params:[z 8; Z.of_string "4294967295"] "rotate_left"
     Z3_Bv_Syntax.op_rotate_left [bv8] bv8 [A.Var (z 0, bv8)]))
    "holds((rotate_left[8,4294967295] #0:BV8))";
  expect "extended rotation preserves its count operand"
    (text (operator ~params:[z 8] "ext_rotate_right"
     Z3_Bv_Syntax.op_ext_rotate_right [bv8; bv8] bv8 [A.Var (z 0, bv8); A.Var (z 1, bv8)]))
    "holds((ext_rotate_right[8] #0:BV8 #1:BV8))";
  expect "arithmetic shift preserves its count operand"
    (text (operator ~params:[z 8] "bvashr" Z3_Bv_Syntax.op_ashr
      [bv8; bv8] bv8 [A.Var (z 0, bv8); A.Var (z 1, bv8)]))
    "holds((bvashr[8] #0:BV8 #1:BV8))";
  expect "bit predicate shows its operand width and bit index"
    (text (operator ~params:[z 8; z 7] "bit2bool" Z3_Bv_Syntax.op_bit2bool
      [bv8] bool_sort [A.Var (z 0, bv8)]))
    "holds((bit2bool[8,7]:Bool #0:BV8))";
  let t5 = base "sort!5:T" and t6 = base "sort!6:T" in
  expect "unknown interpreted head over one user sort"
    (text (operator "weird" (z 999) [t5] t5 [constant "decl!6:t" t5])) "holds((weird t#6:T#5))";
  expect "unknown interpreted head between two user sorts of one name"
    (text (operator "weird" (z 999) [t6] t5 [constant "decl!6:t" t6])) "holds((weird:T#5 t#6:T#6))";
  expect "unknown interpreted constant" (text (constant ~interp:(z 999) "weird" int_sort)) "holds(weird:Int)";
  expect "unknown interpreted array constant" (text (constant ~interp:(z 999) "weird" arrays)) "holds(weird:(Array Int Int))";
  expect "a user sort named Bool is not Bool" (text (constant ~interp:(z 999) "weird" (base "sort!8:Bool"))) "holds(weird:Bool#8)";
  (* where the argument is cut by the depth limit the sort is printed; so are sorts too deep or too wide to be compared *)
  let sum = ref x_real in
  for _ = 1 to 100 do sum := operator "+" Z3_Ast_Tags.op_arith_add [real_sort; real_sort] real_sort [!sum; x_real] done;
  let rendered, cut = R.judgment_text (US.Holds !sum) in
  require (cut && String.starts_with ~prefix:"holds((+ (+ (+ " rendered && contains rendered "(+:Real <...depth> <...depth>)")
    "a cut argument left the sum without its sort";
  let nested_sort n = let s = ref bool_sort in for _ = 1 to n do s := A.ArraySort ([int_sort], !s) done; !s in
  let store_over sort_value =
    A.App (declaration ~interp:Z3_Ast_Tags.op_store "store" [sort_value] sort_value, [A.Var (z 0, sort_value)]) in
  expect "store over a moderately nested sort" (let s = nested_sort 3 in text (store_over s))
    "holds((store #0:(Array Int (Array Int (Array Int Bool)))))";
  let rendered, cut = R.judgment_text (US.Holds (store_over (nested_sort 100))) in
  require (cut && String.starts_with ~prefix:"holds((store:(Array Int (Array Int " rendered && contains rendered "<...depth>")
    "sorts nested beyond the limit were compared";
  let rec shared n = if n = 0 then int_sort else (let s = shared (n - 1) in A.ArraySort ([s; s], bool_sort)) in
  let started = Sys.time () in
  let rendered, cut = R.judgment_text (US.Holds (store_over (shared 40))) in
  require (Sys.time () -. started < 5.0) "sorts sharing their parts were compared without a budget";
  require (cut && String.starts_with ~prefix:"holds((store:(Array " rendered) "sorts sharing their parts were compared";
  let nested = ref bool_sort in
  for _ = 1 to 100 do nested := A.ArraySort ([int_sort], !nested) done;
  let rendered, cut =
    R.judgment_text (US.Holds (A.App (declaration ~interp:Z3_Ast_Tags.op_const_array "const" [bool_sort] !nested, [truth]))) in
  require (cut && String.length rendered < 700 && String.starts_with ~prefix:"holds((const:(Array Int (Array Int " rendered)
    "a deeply nested array range was not cut with a marker";
  (* chains of heads: an omitted range follows from what is printed; what is cut, not compared or does not print its own sort keeps it *)
  let over_bv = text (const_array [bv8] int_sort zero) in
  expect "constant array over a bit-vector domain" over_bv "holds((const:(Array BV8 Int) 0))";
  require (over_bv <> over_int && over_bv <> over_real) "constant arrays over Int, Real and bit-vector domains read alike";
  let numeral_of range n = constant ~interp:Z3_Ast_Tags.op_num_rational ~params:[z n; Z.one] "numeral" range in
  expect "integral Real numeral under a sum"
    (text (operator "+" Z3_Ast_Tags.op_arith_add [real_sort; real_sort] real_sort [numeral_of real_sort 2; x_real]))
    "holds((+ 2:Real #1:Real))";
  expect "integer literal under a sum"
    (text (operator "+" Z3_Ast_Tags.op_arith_add [int_sort; int_sort] int_sort [numeral_of int_sort 2; y_int]))
    "holds((+ 2 #2:Int))";
  expect "select of a store of a constant array"
    (text (A.App (declaration ~interp:Z3_Ast_Tags.op_select "select" [arrays; int_sort] int_sort,
                  [store_of (const_array [int_sort] int_sort zero); zero])))
    "holds((select:Int (store (const:(Array Int Int) 0) 0 0) 0))";
  let ite_int a b = operator "ite" Z3_Ast_Tags.op_ite [bool_sort; int_sort; int_sort] int_sort [c_bool; a; b] in
  expect "nested conditionals" (text (ite_int (ite_int zero y_int) y_int))
    "holds((ite:Int #3:Bool (ite:Int #3:Bool 0 #2:Int) #2:Int))";
  expect "a lambda argument does not print its sort"
    (text (store_of (A.Quantifier (A.Lambda_k, [int_sort], arrays, A.Var (z 0, int_sort)))))
    "holds((store:(Array Int Int) (lambda [Int] #0:Int) 0 0))";
  let int_sum = ref y_int in
  for _ = 1 to 100 do int_sum := operator "+" Z3_Ast_Tags.op_arith_add [int_sort; int_sort] int_sort [!int_sum; y_int] done;
  let rendered, cut = R.judgment_text (US.Holds (operator "to_real" Z3_Ast_Tags.op_to_real [int_sort] real_sort [!int_sum])) in
  require (cut && String.starts_with ~prefix:"holds((to_real:Real (+ (+ " rendered && contains rendered "(+:Int <...depth> <...depth>)")
    "a conversion of a cut sum lost a sort";
  let real_sum = operator "+" Z3_Ast_Tags.op_arith_add [real_sort; real_sort] real_sort [x_real; x_real] in
  let node_limited fillers =
    R.judgment_text (US.Holds (A.App (declaration "decl!8:h" [] int_sort, List.init fillers (fun _ -> zero) @ [real_sum]))) in
  let rendered, cut = node_limited 998 in
  require (cut && contains rendered "(+:Real <...nodes>") "a head whose argument is cut at the node limit lost its sort";
  let rendered, cut = node_limited 997 in
  require (cut && contains rendered "(+ #1:Real <...nodes>") "a head whose first argument is printed printed a range";
  let long_sort n = base (String.make n 'S') in
  let rendered = text (store_over (long_sort 5000)) in
  require (String.starts_with ~prefix:"holds((store:|S" rendered && contains rendered "<4904 more bytes>")
    "sort names beyond the comparison limit were compared";
  require (String.starts_with ~prefix:"holds((store #0:|S" (text (store_over (long_sort 100))))
    "equal sort names of 100 bytes were not recognized";
  let rendered, cut =
    R.judgment_text (US.Holds (operator "+" Z3_Ast_Tags.op_arith_add [real_sort; real_sort] real_sort (x_real :: List.init 3000 (fun _ -> x_real)))) in
  require (cut && String.starts_with ~prefix:"holds((+ #1:Real #1:Real" rendered && String.ends_with ~suffix:"<...chars>" rendered)
    "output clipping hid where the text ends";
  (* the report: premise limit, other stages, accepted proofs and huge counts *)
  let five = constant ~interp:Z3_Ast_Tags.op_num_rational ~params:[z 5; Z.one] "numeral" int_sort in
  let x = constant "decl!3:x" int_sort in
  let conclusion = A.App (declaration ~interp:Z3_Ast_Tags.op_eq "=" [int_sort; int_sort] bool_sort, [x; five]) in
  let ids = List.init 10 (fun i -> z (100 + i)) in
  let leaf = { PS.rule = US.Unverified "th-lemma"; formula = conclusion; premise_ids = ids } in
  let doc = { PS.declarations = []; expressions = []; assertions = []; entries = [leaf]; root = Z.zero } in
  let obligation ?(premises = []) count =
    { PS.obligation_index = Z.zero; obligation_rule = leaf.PS.rule; obligation_conclusion = US.Holds conclusion;
      obligation_premises = premises; obligation_source = conclusion; obligation_count = count } in
  let premises = List.init 10 (fun i -> if i mod 2 = 0 then US.Holds p else US.Equal (x, x)) in
  expect "premise limit"
    (R.report_text 1 "PARTIAL 1" doc (PS.DocumentChecked (Z.one, [obligation ~premises Z.one])))
    (lines ["readable\tquery=1\tverdict=PARTIAL 1\tpending=1\tfamilies=1\tshown=1";
            "readable\tfamily=1/1\trule=th-lemma\tcount=1\tmembers=1\tnode=0\tnode-pending=1";
            "  node 0: premises: #100 #101 #102 #103 #104 #105 #106 #107 ...<2 more>";
            "  premise #100: holds(p#1:Bool)"; "  premise #101: equal(x#3:Int, x#3:Int)";
            "  premise #102: holds(p#1:Bool)"; "  premise #103: equal(x#3:Int, x#3:Int)";
            "  premise #104: holds(p#1:Bool)"; "  premise #105: equal(x#3:Int, x#3:Int)";
            "  premise #106: holds(p#1:Bool)"; "  premise #107: equal(x#3:Int, x#3:Int)";
            "  ...<2 more premises omitted>";
            "  conclusion: holds((= x#3:Int 5))"; "  source formula: same as conclusion";
            "readable\tend\tquery=1"]);
  expect "missing-premise rejection names the node and its premise ids"
    (R.report_text 8 "REJECT" doc (PS.DocumentRejected (PS.MissingPremise, Some Z.zero, None)))
    (lines ["readable\tquery=8\tverdict=REJECT\tstage=missing-premise\tindex=0";
            "  node 0: rule=th-lemma premises: #100 #101 #102 #103 #104 #105 #106 #107 ...<2 more>";
            "  source formula: none reported"; "readable\tend\tquery=8"]);
  expect "entry rejection without an index"
    (R.report_text 9 "REJECT" doc (PS.DocumentRejected (PS.ProofEntry, None, None)))
    (lines ["readable\tquery=9\tverdict=REJECT\tstage=proof-entry\tindex=-"; "  source formula: none reported";
            "readable\tend\tquery=9"]);
  expect "accepted proof" (R.report_text 2 "ACCEPT" doc (PS.DocumentChecked (Z.zero, [])))
    (lines ["readable\tquery=2\tverdict=ACCEPT\tpending=0\tfamilies=0\tshown=0"; "readable\tend\tquery=2"]);
  let bare = { doc with PS.entries = [{ leaf with PS.premise_ids = [] }] } in
  let big = Z.pow (z 10) 200 in
  expect "huge counts"
    (R.report_text 1 "PARTIAL" bare (PS.DocumentChecked (big, [obligation big])))
    (lines ["readable\tquery=1\tverdict=PARTIAL\tpending=" ^ huge "+" ^ "\tfamilies=1\tshown=1";
            "readable\tfamily=1/1\trule=th-lemma\tcount=" ^ huge "+" ^ "\tmembers=1\tnode=0\tnode-pending=" ^ huge "+";
            "  node 0: premises: none"; "  conclusion: holds((= x#3:Int 5))"; "  source formula: same as conclusion";
            "readable\tend\tquery=1"])

let identity_and_binders () =
  let c = context () in
  let inputs = parse c
      "(declare-sort U 0)(declare-fun f (U) U)\
       (assert (forall ((x U)) (= (f x) x)))" in
  let st = B.marshal_expressions (B.empty_state ()) inputs in
  (match B.cached_expression st (List.hd inputs) with
   | A.Quantifier (A.Forall_k, [_], s, _) ->
       require (s = A.bool_sort) "quantifier result sort changed"
   | _ -> failwith "quantifier was not marshaled");
  let st = B.marshal_expressions (B.empty_state ())
      (parse c "(assert (= ((_ extract 3 0) #x12) ((_ extract 7 4) #x12)))") in
  let extracts = List.filter (fun d -> d.A.interp = Some Z3_Bv_Syntax.op_extract)
      st.all_declarations in
  require (List.sort compare (List.map (fun d -> d.A.int_params) extracts) =
      List.map (List.map Z.of_int) [[8; 3; 0]; [8; 7; 4]])
    "native extraction widths or indices were lost";
  let st = B.marshal_expressions (B.empty_state ())
      (parse c "(assert (= ((_ rotate_left 1) #x12) ((_ rotate_left 2) #x12)))") in
  let opaque = List.filter (fun d -> d.A.interp = None && d.domain <> [])
      st.all_declarations in
  require (List.length opaque = 2) "parameterized declarations were merged";
  require ((List.nth opaque 0).decl_name <> (List.nth opaque 1).decl_name)
    "opaque declaration identity was lost"

let arithmetic_cast_transport () =
  let c = context () in
  let native = parse c
      "(declare-const r Real)\
       (assert (= (to_int r) 0))(assert (is_int r))" in
  let real = Z3native.mk_real_sort c in
  let r = Z3native.mk_const c (Z3native.mk_string_symbol c "opaque-r") real in
  let opaque name range =
    let d = Z3native.mk_func_decl c (Z3native.mk_string_symbol c name) 1 [real] range in
    Z3native.mk_app c d 1 [r] in
  let native = native @ [opaque "to_int" (Z3native.mk_int_sort c);
                         opaque "is_int" (Z3native.mk_bool_sort c)] in
  let st = B.marshal_expressions (B.empty_state ()) native in
  List.iter (fun (name, tag, range) ->
    let declarations = List.filter (fun d -> d.A.interp = Some tag) st.all_declarations in
    require (List.length declarations = 1) ("native cast tag missing: " ^ name);
    let d = List.hd declarations in
    require (d.A.decl_name = name && d.domain = [fixture_sort "Real"] &&
             d.range = range && d.int_params = [])
      ("native cast metadata changed: " ^ name))
    ["to_int", Z3_Ast_Tags.op_to_int, fixture_sort "Int";
     "is_int", Z3_Ast_Tags.op_is_int, A.bool_sort];
  require (List.length (List.filter (fun d -> d.A.interp = None && d.domain <> [])
                         st.all_declarations) = 2)
    "uninterpreted casts acquired builtin semantics";
  List.iter (fun (name, source) ->
    let assertions, proof = unsat source in
    let doc, schema = B.marshal_with_datatypes assertions proof in
    require (SP.check_document_epsilon schema doc = Some Z.zero)
      ("native arithmetic cast refutation was not certified: " ^ name))
    ["negative floor", "(assert (= (to_int (- (/ 1.0 2.0))) 0))";
     "nonintegral rational", "(assert (is_int (/ 1.0 2.0)))"]

let arithmetic_bound_transport () =
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  let check name native =
    let st = B.marshal_expressions (B.empty_state ()) native in
    match List.map (B.cached_expression st) native with
    | [a; b] ->
      require (accepted a b) ("native arithmetic bound was not certified: " ^ name);
      require (not (accepted a (R.mk_not_expr b)))
        ("native arithmetic bound accepted an inverted target: " ^ name)
    | _ -> failwith ("expected two native arithmetic endpoints: " ^ name) in
  List.iter (fun (name, source) -> check name (parse (context ()) source))
    ["paired integer product",
     "(declare-const x Int)(declare-const y Int)\
      (assert (>= (* x x y y) 0))(assert true)";
     "integer sum strict bound",
     "(declare-const x Int)(declare-const y Int)\
      (assert (< (+ (* x x) (* y y)) (- 1)))(assert false)";
     "real sum strict bound",
     "(declare-const r Real)(declare-const t Real)\
      (assert (> (+ (* r r) (* t t)) (- 1.0)))(assert true)";
     "impossible integer equality",
     "(declare-const x Int)(declare-const y Int)\
      (assert (= (+ (* x x) (* y y)) (- 1)))(assert false)";
     "floor upper bound",
     "(declare-const r Real)\
      (assert (<= (to_int r) 2))(assert (< r 3.0))";
     "floor equality interval",
     "(declare-const r Real)\
      (assert (= (to_int r) 2))(assert (and (>= r 2.0) (< r 3.0)))"];
  let c = context () in
  let real = Z3native.mk_real_sort c in
  let r = Z3native.mk_const c (Z3native.mk_string_symbol c "r") real in
  (* Post-order rewrite leaves contain signed numerals, not unary-minus apps. *)
  check "negative floor bound"
    [Z3native.mk_le c (Z3native.mk_real2int c r)
       (Z3native.mk_numeral c "-2" (Z3native.mk_int_sort c));
     Z3native.mk_lt c r (Z3native.mk_numeral c "-1" real)]

let arithmetic_zero_consecutive_transport () =
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  let check name native =
    let st = B.marshal_expressions (B.empty_state ()) native in
    match List.map (B.cached_expression st) native with
    | [a; b] ->
      require (accepted a b) ("native arithmetic zero/consecutive rule was not certified: " ^ name);
      require (not (accepted a (R.mk_not_expr b)))
        ("native arithmetic zero/consecutive rule accepted an inverted target: " ^ name)
    | _ -> failwith ("expected two native arithmetic endpoints: " ^ name) in
  List.iter (fun (name, source) -> check name (parse (context ()) source))
    ["integer nonpositive squares",
     "(declare-const x Int)(declare-const y Int)\
      (assert (<= (+ (* x x) (* y y)) 0))(assert (and (= x 0) (= y 0)))";
     "integer zero squares",
     "(declare-const x Int)(declare-const y Int)\
      (assert (= (+ (* x x) (* y y)) 0))(assert (and (= x 0) (= y 0)))";
     "real zero squares",
     "(declare-const r Real)(declare-const t Real)\
      (assert (= (+ (* r r) (* t t)) 0.0))(assert (and (= r 0.0) (= t 0.0)))";
     "integer zero product",
     "(declare-const x Int)(declare-const y Int)\
      (assert (= (* x y) 0))(assert (or (= x 0) (= y 0)))";
     "real zero product",
     "(declare-const r Real)(declare-const t Real)\
      (assert (= (* t r) 0.0))(assert (or (= r 0.0) (= t 0.0)))";
     "factored zero product",
     "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
      (assert (= (+ (* x y) (* x z)) 0))(assert (or (= x 0) (= (+ y z) 0)))";
     "consecutive successor",
     "(declare-const x Int)(assert (>= (* (+ x 1) x) 0))(assert true)";
     "consecutive successor permutation",
     "(declare-const x Int)(assert (>= (* x (+ x 1)) 0))(assert true)"];
  let c = context () in
  let sort = Z3native.mk_int_sort c in
  let x = Z3native.mk_const c (Z3native.mk_string_symbol c "x") sort in
  let shifted = Z3native.mk_add c 2 [x; Z3native.mk_numeral c "-1" sort] in
  let zero = Z3native.mk_numeral c "0" sort in
  List.iter (fun (name, factors) ->
    check name [Z3native.mk_ge c (Z3native.mk_mul c 2 factors) zero; Z3native.mk_true c])
    ["consecutive predecessor", [shifted; x];
     "consecutive predecessor permutation", [x; shifted]]

let arithmetic_product_sign_transport () =
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  List.iter (fun (name, source) ->
    let native = parse (context ()) source in
    let st = B.marshal_expressions (B.empty_state ()) native in
    match List.map (B.cached_expression st) native with
    | [a; b] ->
      require (accepted a b) ("native arithmetic product sign was not certified: " ^ name);
      require (not (accepted a (R.mk_not_expr b)))
        ("native arithmetic product sign accepted an inverted target: " ^ name)
    | _ -> failwith ("expected two native product-sign endpoints: " ^ name))
    ["integer product",
     "(declare-const x Int)(declare-const y Int)\
      (assert (<= (* x y) 0))\
      (assert (or (not (= (>= x 0) (>= y 0))) (or (= x 0) (= y 0))))";
     "integer factor permutation",
     "(declare-const x Int)(declare-const y Int)\
      (assert (<= (* y x) 0))\
      (assert (or (not (= (>= x 0) (>= y 0))) (or (= x 0) (= y 0))))";
     "native factored integer leaf",
     "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
      (assert (<= (+ (* x y) (* x z)) 0))\
      (assert (or (not (= (>= x 0) (>= (+ z y) 0))) (or (= x 0) (= (+ z y) 0))))";
     "real product",
     "(declare-const x Real)(declare-const y Real)\
      (assert (<= (* x y) 0.0))\
      (assert (or (not (= (>= x 0.0) (>= y 0.0))) (or (= x 0.0) (= y 0.0))))";
     "factored real product",
     "(declare-const x Real)(declare-const y Real)(declare-const z Real)\
      (assert (<= (+ (* x y) (* x z)) 0.0))\
      (assert (or (not (= (>= x 0.0) (>= (+ z y) 0.0))) (or (= x 0.0) (= (+ z y) 0.0))))"]

let arithmetic_cast_comparison_transport () =
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  let check name source =
    let native = parse (context ()) source in
    let st = B.marshal_expressions (B.empty_state ()) native in
    match List.map (B.cached_expression st) native with
    | [a; b] ->
      require (accepted a b) ("native arithmetic cast comparison was not certified: " ^ name);
      require (not (accepted a (R.mk_not_expr b)))
        ("native arithmetic cast comparison accepted an inverted target: " ^ name)
    | _ -> failwith ("expected two native cast-comparison endpoints: " ^ name) in
  List.iter (fun op -> check op
    (Printf.sprintf
      "(declare-const x Int)(declare-const y Int)\
       (assert (%s (to_real x) (to_real y)))\
       (assert (%s (+ (to_int (to_real x)) (* -1 (to_int (to_real y)))) 0))" op op))
    ["<="; "<"; ">="; ">"; "="];
  check "compound integer operand"
    "(declare-const x Int)(declare-const y Int)\
     (assert (<= (to_real (+ x y)) (to_real y)))\
     (assert (<= (+ (to_int (to_real (+ x y))) (* -1 (to_int (to_real y)))) 0))"

let arithmetic_guarded_division_transport () =
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  let check (name, source, target) =
    let native = parse (context ())
      (Printf.sprintf
        "(declare-const x Int)(declare-const y Int)\
         (assert (= %s %s))(assert (= %s 0))" source target source) in
    let st = B.marshal_expressions (B.empty_state ()) native in
    match List.map (B.cached_expression st) native with
    | [A.App (_, [a; b]); A.App (_, [other; zero])] ->
      require (a = other) ("guarded division endpoints have different sources: " ^ name);
      require (accepted a b) ("native guarded division was not certified: " ^ name);
      require (not (accepted a zero))
        ("native guarded division discarded the zero-divisor case: " ^ name)
    | _ -> failwith ("expected native guarded division equalities: " ^ name) in
  List.iter check [
    "self division", "(div x x)", "(ite (= x 0) (div 0 0) 1)";
    "self modulo", "(mod x x)", "(ite (= x 0) (mod 0 0) 0)";
    "symbolic idempotence", "(mod (mod x y) y)",
      "(ite (= y 0) (mod (mod x 0) 0) (mod x y))";
    "compound self division", "(div (+ x y) (+ x y))",
      "(ite (= (+ x y) 0) (div 0 0) 1)";
    "compound self modulo", "(mod (+ x y) (+ x y))",
      "(ite (= (+ x y) 0) (mod 0 0) 0)";
    "compound modulus", "(mod (mod x (+ y (- 1))) (+ y (- 1)))",
      "(ite (= (+ y (- 1)) 0) (mod (mod x 0) 0) (mod x (+ y (- 1))))"
  ]

let arithmetic_modular_normalization_transport () =
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  let check expected (name, source, target) =
    let native = parse (context ())
      (Printf.sprintf
        "(declare-const x Int)(declare-const y Int)(declare-const c Bool)\
         (declare-const other Bool)(assert (= %s %s))" source target) in
    let st = B.marshal_expressions (B.empty_state ()) native in
    match List.map (B.cached_expression st) native with
    | [A.App (_, [a; b])] ->
      require (accepted a b = expected) ("native modular normalization mismatch: " ^ name);
      require (accepted b a = expected) ("native reverse modular normalization mismatch: " ^ name)
    | _ -> failwith ("expected a native modular equality: " ^ name) in
  List.iter (check true) [
    "positive divisor", "(mod (+ (* 7 x) 8) 5)", "(mod (+ (* 2 x) 3) 5)";
    "negative divisor", "(mod (+ (* 7 x) 8) -5)", "(mod (+ (* 2 x) 3) -5)";
    "symbolic multiple", "(mod (+ x (* 4 y)) y)", "(mod x y)";
    "negative modulus", "(mod x (* -1 y))", "(mod x y)";
    "opaque integer atom", "(mod (+ (* 7 (* x y)) 8) 5)", "(mod (+ (* 2 (* x y)) 3) 5)";
    "zero-divisor congruence", "(mod (+ x (* 0 y)) 0)", "(mod x 0)";
    "nested sum positive", "(mod (+ (mod x 5) y) 5)", "(mod (+ x y) 5)";
    "nested sum negative", "(mod (+ (mod x -5) y) -5)", "(mod (+ x y) -5)";
    "nested product left", "(mod (* (mod x 5) y) 5)", "(mod (* x y) 5)";
    "nested sum right", "(mod (+ y (mod x 5)) 5)", "(mod (+ y x) 5)";
    "common positive factor", "(mod (* 2 x) 6)", "(* 2 (mod x 3))";
    "common factor negative modulus", "(mod (* 2 x) -6)", "(* 2 (mod x -3))";
    "conditional modulus", "(mod x (ite c 3 5))", "(ite c (mod x 3) (mod x 5))";
    "conditional zero modulus", "(mod x (ite c 0 -3))", "(ite c (mod x 0) (mod x -3))";
    "nested product right", "(mod (* y (mod x 5)) 5)", "(mod (* y x) 5)";
    "modulo upper bound", "(< (mod x 5) 5)", "true";
    "negative divisor upper bound", "(< (mod x -5) 5)", "true";
    "wider modulo upper bound", "(< (mod x 5) 6)", "true";
    "nested modulo upper bound", "(< (mod (mod x 7) 5) 5)", "true"
  ];
  List.iter (check false) [
    "wrong coefficient", "(mod (+ (* 7 x) 8) 5)", "(mod (+ (* 3 x) 3) 5)";
    "wrong constant", "(mod (+ (* 7 x) 8) 5)", "(mod (+ (* 2 x) 2) 5)";
    "changed divisor", "(mod (+ (* 7 x) 8) 5)", "(mod (+ (* 2 x) 3) 3)";
    "symbolic offset", "(mod (+ x (* 4 y)) y)", "(mod (+ x 1) y)";
    "nonunit sign", "(mod x (* -2 y))", "(mod x y)";
    "invented zero-divisor law", "(mod (+ x 1) 0)", "(mod x 0)";
    "nested changed modulus", "(mod (+ (mod x 3) y) 5)", "(mod (+ x y) 5)";
    "nested zero modulus", "(mod (+ (mod x 0) y) 0)", "(mod (+ x y) 0)";
    "wrong reduced modulus", "(mod (* 2 x) 6)", "(* 2 (mod x 2))";
    "changed common factor", "(mod (* 2 x) 6)", "(* 3 (mod x 3))";
    "zero common factor", "(mod (* 0 x) 0)", "(* 0 (mod x 0))";
    "swapped conditional branches", "(mod x (ite c 3 5))", "(ite c (mod x 5) (mod x 3))";
    "changed conditional guard", "(mod x (ite c 3 5))", "(ite other (mod x 3) (mod x 5))";
    "zero-divisor upper bound", "(< (mod x 0) 5)", "true";
    "too small modulo upper bound", "(< (mod x 5) 4)", "true";
    "negative modulo upper bound", "(< (mod x -5) -5)", "true";
    "wrong modulo range verdict", "(< (mod x 5) 5)", "false"
  ]

let arithmetic_modular_inverse_transport () =
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  let check expected (source, target) =
    let c = context () in
    let native = parse c (Printf.sprintf
      "(declare-const x Int)(declare-const y Int)(assert (= %s %s))" source target) in
    let st = B.marshal_expressions (B.empty_state ()) native in
    match List.map (B.cached_expression st) native with
    | [A.App (_, [a; b])] ->
      require (accepted a b = expected && accepted b a = expected)
        ("native modular inverse mismatch: " ^ source)
    | _ -> failwith "expected native modular inverse equality" in
  List.iter (check true) [
    "(= (mod (* 3 x) 5) 1)", "(= (mod x 5) 2)";
    "(= (mod (* 3 x) -5) 1)", "(= (mod x -5) 2)";
    "(= (mod (+ (* -2 x) (* -2 y)) 5) 1)", "(= (mod (+ x y) 5) 2)";
    "(= (mod (+ (* 3 x) (* 5 y) 10) 5) 1)", "(= (mod x 5) 2)";
    "(= (mod (* 5 x) 6) 4)", "(= (mod x 6) 2)";
    "(= (mod (* 2 x) 1) 0)", "(= (mod x 1) 0)"
  ];
  List.iter (check false) [
    "(= (mod (* 2 x) 6) 2)", "(= (mod x 6) 1)";
    "(= (mod (* 3 x) 5) 1)", "(= (mod x 5) 3)";
    "(= (mod (* 3 x) 5) 1)", "(= (mod y 5) 2)";
    "(= (mod (* 3 x) 5) 1)", "(= (mod x 7) 2)";
    "(= (mod (* 3 x) 0) 1)", "(= (mod x 0) 2)";
    "(= (mod (* 3 x) 5) 1)", "(= (mod x 5) 7)"
  ]

let arithmetic_length_transport () =
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  let check expected (source, target) =
    let c = context () in
    let native = parse c (Printf.sprintf
      "(declare-const text String)(declare-const seq (Seq Int))\
       (declare-fun length (String) Int)(assert (= %s %s))"
      source target) in
    let st = B.marshal_expressions (B.empty_state ()) native in
    match List.map (B.cached_expression st) native with
    | [A.App (_, [a; b])] ->
      require (accepted a b = expected && accepted b a = expected)
        ("native length-bound mismatch: " ^ source)
    | _ -> failwith "expected native length-bound equality" in
  List.iter (check true) [
    "(<= (str.len text) -1)", "false";
    "(< (str.len text) 0)", "false";
    "(> 0 (str.len text))", "false";
    "(>= (str.len text) 0)", "true";
    "(<= 0 (str.len text))", "true";
    "(> (str.len text) -1)", "true";
    "(< -1 (str.len text))", "true";
    "(<= (seq.len seq) -1)", "false"
  ];
  List.iter (check false) [
    "(<= (str.len text) 0)", "false";
    "(>= (str.len text) 1)", "true";
    "(> (str.len text) 0)", "true";
    "(< (str.len text) 1)", "false";
    "(< (str.len text) 0)", "true";
    "(<= (seq.len seq) 0)", "false";
    "(<= (length text) -1)", "false"
  ]

let arithmetic_power_transport () =
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  let check expected (source, target) =
    let c = context () in
    let native = parse c (Printf.sprintf
      "(declare-const x Int)(declare-const e Int)(declare-const r Real)\
       (declare-fun power (Int Int) Int)(assert (= %s %s))"
      source target) in
    let st = B.marshal_expressions (B.empty_state ()) native in
    match List.map (B.cached_expression st) native with
    | [A.App (_, [a; b])] ->
      require (accepted a b = expected && accepted b a = expected)
        ("native Int-power mismatch: " ^ source)
    | _ -> failwith "expected native Int-power equality" in
  List.iter (check true) [
    "(^ 1 e)", "1";
    "(^ x 0)", "1";
    "(^ x 1)", "x";
    "(^ 2 5)", "32";
    "(^ 2 64)", "18446744073709551616";
    "(^ 2 -3)", "0";
    "(^ -1 -3)", "-1";
    "(^ -1 -4)", "1";
    "(^ 0 0)", "1";
    "(^ 0 -1)", "0";
    "(^ x -3)", "(ite (= x 1) 1 (ite (= x -1) -1 0))";
    "(^ x -4)", "(ite (= x 1) 1 (ite (= x -1) 1 0))";
    "(^ 0 e)", "(ite (= e 0) 1 0)";
    "(^ -1 e)", "(ite (= (mod e 2) 0) 1 -1)"
  ];
  List.iter (check false) [
    "(^ 2 5)", "31";
    "(^ x -1)", "0";
    "(^ 2 65)", "36893488147419103232";
    "(^ 1.0 r)", "1.0";
    "(power 1 e)", "1";
    "(^ x -3)", "(ite (= x 1) 1 (ite (= x -1) 1 0))";
    "(^ x -4)", "(ite (= x 1) 1 (ite (= x -1) -1 0))";
    "(^ x 3)", "(ite (= x 1) 1 (ite (= x -1) -1 0))";
    "(^ 0 e)", "(ite (= e 0) 0 1)";
    "(^ -1 e)", "(ite (= (mod e 3) 0) 1 -1)"
  ]

let arithmetic_signed_remainder_transport () =
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  let check expected (name, source, target) =
    let native = parse (context ())
      (Printf.sprintf
        "(declare-const x Int)(declare-const y Int)(assert (= %s %s))" source target) in
    let st = B.marshal_expressions (B.empty_state ()) native in
    match List.map (B.cached_expression st) native with
    | [A.App (_, [(A.App (f, args) as a); b])] ->
      require (f.A.decl_name = "rem" && f.A.interp = Some (Z.of_int 37))
        ("native signed remainder lost its distinct operator tag: " ^ name);
      require (accepted a b = expected) ("native signed remainder mismatch: " ^ name);
      require (accepted b a = expected) ("native reverse signed remainder mismatch: " ^ name);
      if expected then
        List.iter (fun forged ->
          require (not (accepted (A.App (forged, args)) b))
            ("native signed remainder accepted counterfeit metadata: " ^ name))
          [{ f with A.interp = None };
           { f with A.interp = Some (Z.of_int 34) };
           { f with A.int_params = [Z.one] }]
    | _ -> failwith ("expected a native signed remainder equality: " ^ name) in
  List.iter (check true) [
    "positive numerals", "(rem 7 3)", "1";
    "negative numerator", "(rem -7 3)", "2";
    "negative divisor", "(rem 7 -3)", "-1";
    "both negative", "(rem -7 -3)", "-2";
    "unit divisor", "(rem x 1)", "0";
    "negative unit divisor", "(rem x -1)", "0";
    "positive lowering", "(rem x 3)", "(mod x 3)";
    "negative lowering", "(rem x -3)", "(* -1 (mod x -3))";
    "native unary lowering", "(rem x -3)", "(- (mod x -3))";
    "zero alias", "(rem x 0)", "(mod x 0)";
    "symbolic unary lowering", "(rem x y)", "(ite (>= y 0) (mod x y) (- (mod x y)))";
    "symbolic product lowering", "(rem x y)", "(ite (>= y 0) (mod x y) (* -1 (mod x y)))";
    "zero sign lowering", "(rem x 0)", "(ite (>= 0 0) (mod x 0) (- (mod x 0)))";
    "compound numerator", "(rem (+ x y) 3)", "(mod (+ x y) 3)"
  ];
  List.iter (check false) [
    "wrong numeral sign", "(rem -7 -3)", "2";
    "missing negation", "(rem x -3)", "(mod x -3)";
    "extra negation", "(rem x 3)", "(* -1 (mod x 3))";
    "invented zero value", "(rem x 0)", "0";
    "changed zero numerator", "(rem x 0)", "(mod y 0)";
    "changed numerator", "(rem x 3)", "(mod y 3)";
    "changed divisor", "(rem x 3)", "(mod x 4)";
    "swapped branches", "(rem x y)", "(ite (>= y 0) (- (mod x y)) (mod x y))";
    "changed sign bound", "(rem x y)", "(ite (>= y 1) (mod x y) (- (mod x y)))";
    "changed sign operand", "(rem x y)", "(ite (>= x 0) (mod x y) (- (mod x y)))";
    "changed negative operand", "(rem x y)", "(ite (>= y 0) (mod x y) (- (mod y y)))";
    "missing symbolic guard", "(rem x y)", "(mod x y)"
  ]

let arithmetic_divisibility_transport () =
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  List.iter (fun k ->
    let c = context () in
    let x = List.hd (parse c "(declare-const x Int)(assert (= x x))") in
    let x = Z3native.get_app_arg c (Z3native.to_app c x) 0 in
    let numeral = Z3native.mk_numeral c k (Z3native.mk_int_sort c) in
    let source = Z3native.mk_divides c numeral x in
    let remainder = Z3native.mk_mod c x numeral in
    let zero = Z3native.mk_numeral c "0" (Z3native.mk_int_sort c) in
    let target = Z3native.mk_eq c remainder zero in
    let st = B.marshal_expressions (B.empty_state ()) [source; target] in
    let a, b = B.cached_expression st source, B.cached_expression st target in
    match a with
    | A.App (f, args) ->
      require (f.A.decl_name = "divisible" && f.A.interp = Some (Z.of_int 38) &&
               f.A.int_params = [Z.of_string k]) "native divisibility lost its unsigned index";
      let expected = k <> "0" in
      require (accepted a b = expected) "native indexed divisibility mismatch";
      require (accepted b a = expected) "native reverse indexed divisibility mismatch";
      if expected then
        List.iter (fun forged ->
          require (not (accepted (A.App (forged, args)) b))
            "native indexed divisibility accepted counterfeit metadata")
          [{ f with A.interp = None };
           { f with A.decl_name = "divides" };
           { f with A.int_params = [] };
           { f with A.int_params = [Z.of_string "4294967296"] };
           { f with A.int_params = [Z.neg (Z.of_string k)] }]
    | _ -> failwith "expected native indexed divisibility")
    ["0"; "1"; "3"; "2147483648"; "4294967295"];
  let native = parse (context ())
    "(declare-fun divisible (Int) Bool)(declare-const x Int)\
     (assert (= (divisible x) (= (mod x 3) 0)))" in
  let st = B.marshal_expressions (B.empty_state ()) native in
  match B.cached_expression st (List.hd native) with
  | A.App (_, [(A.App (f, _) as a); b]) ->
    require (f.A.interp = None) "uninterpreted divisible acquired a theory tag";
    require (not (accepted a b)) "uninterpreted divisible acquired modulo semantics"
  | _ -> failwith "expected uninterpreted divisibility lookalike"

let arithmetic_unary_identity_transport () =
  let c = context () in
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  let int_s, real_s = Z3native.mk_int_sort c, Z3native.mk_real_sort c in
  let x = Z3native.mk_const c (Z3native.mk_string_symbol c "identity-x") int_s in
  let r = Z3native.mk_const c (Z3native.mk_string_symbol c "identity-r") real_s in
  let idiv = Z3native.mk_div c x (Z3native.mk_numeral c "2" int_s) in
  let rdiv = Z3native.mk_div c r (Z3native.mk_numeral c "2" real_s) in
  let pairs =
    [Z3native.mk_int2real c r, r, real_s, "to_real", Z3_Ast_Tags.op_to_real;
     Z3native.mk_real2int c x, x, int_s, "to_int", Z3_Ast_Tags.op_to_int] in
  let canonical_casts =
    [Z3native.mk_int2real c x, r; Z3native.mk_real2int c r, x] in
  let st = B.marshal_expressions (B.empty_state ())
      (idiv :: rdiv :: List.map fst canonical_casts @
       List.map (fun (a, _, _, _, _) -> a) pairs) in
  List.iter (fun (source, target, sort, name, tag) ->
    require (Z3native.get_app_num_args c (Z3native.to_app c source) = 1)
      "native unary identity was not constructed";
    let a, b = B.cached_expression st source, B.cached_expression st target in
    match a with
    | A.App (f, args) ->
      let expected_sort = fixture_sort (if name = "div" || name = "to_int" then "Int" else "Real") in
      require (f.A.decl_name = name && f.A.interp = Some tag &&
               f.A.domain = [expected_sort] && f.A.range = expected_sort &&
               f.A.int_params = []) "native unary identity metadata changed";
      require (accepted a b && accepted b a) "native unary identity was not certified";
      List.iter (fun forged ->
        require (not (accepted (A.App (forged, args)) b))
          "native unary identity accepted counterfeit metadata")
        [{ f with A.interp = None };
         { f with A.decl_name = "identity" };
         { f with A.interp = Some Z3_Ast_Tags.op_mod };
         { f with A.int_params = [Z.one] }];
      let d = Z3native.mk_func_decl c (Z3native.mk_string_symbol c name) 1 [sort] sort in
      let opaque = Z3native.mk_app c d 1 [target] in
      let st = B.marshal_expressions st [opaque] in
      let opaque = B.cached_expression st opaque in
      require (not (accepted opaque b)) "uninterpreted namesake acquired identity semantics"
    | _ -> failwith "expected native unary identity") pairs;
  List.iter (fun (source, target) ->
    require (not (accepted (B.cached_expression st source) (B.cached_expression st target)))
      "canonical division or cast acquired unary identity semantics")
    ([idiv, x; rdiv, r] @ canonical_casts)

let arithmetic_absolute_value_transport () =
  let c = context () in
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  let check expected (source, target) =
    let native = List.hd (parse c
      (Printf.sprintf "(declare-const x Int)(declare-const y Int)(assert (= %s %s))"
        source target)) in
    let st = B.marshal_expressions (B.empty_state ()) [native] in
    match B.cached_expression st native with
    | A.App (_, [a; b]) ->
      require (accepted a b = expected && accepted b a = expected)
        ("native absolute-value rewrite mismatch: " ^ source);
      if expected then
        (match a with
         | A.App (f, args) when f.A.decl_name = "abs" ->
           require (f.A.interp = Some Z3_Ast_Tags.op_abs &&
                    f.A.domain = [fixture_sort "Int"] && f.A.range = fixture_sort "Int" &&
                    f.A.int_params = []) "native abs lost its strict declaration";
           List.iter (fun forged ->
             require (not (accepted (A.App (forged, args)) b))
               "native absolute value accepted counterfeit metadata")
             [{ f with A.interp = None };
              { f with A.decl_name = "absolute" };
              { f with A.interp = Some Z3_Ast_Tags.op_idiv };
              { f with A.int_params = [Z.zero] }]
         | _ -> ())
    | _ -> failwith "expected native absolute-value equation" in
  List.iter (check true)
    ["(abs x)", "(ite (>= x 0) x (- x))";
     "(abs x)", "(ite (>= x 0) x (* (- 1) x))";
     "(abs (+ x y))", "(ite (>= (+ x y) 0) (+ x y) (- (+ x y)))";
     "(abs 7)", "7"; "(abs (- 7))", "7"; "(abs 0)", "0";
     "(abs (- (- 7)))", "7"; "(abs (+ x (- x)))", "0";
     "(+ (abs x) 1)", "(+ (ite (>= x 0) x (- x)) 1)"];
  List.iter (check false)
    ["(abs x)", "(ite (>= x 0) y (- x))";
     "(abs x)", "(ite (>= x 0) x (- y))";
     "(abs x)", "(ite (>= y 0) x (- x))";
     "(abs x)", "(ite (< x 0) x (- x))";
     "(abs (- 7))", "8"; "(abs (- 7))", "(- 7)"];
  let sort = Z3native.mk_int_sort c in
  let x = Z3native.mk_const c (Z3native.mk_string_symbol c "absolute-x") sort in
  let d = Z3native.mk_func_decl c (Z3native.mk_string_symbol c "abs") 1 [sort] sort in
  let opaque = Z3native.mk_app c d 1 [x] in
  let target = Z3native.mk_ite c
    (Z3native.mk_ge c x (Z3native.mk_numeral c "0" sort)) x (Z3native.mk_unary_minus c x) in
  let st = B.marshal_expressions (B.empty_state ()) [opaque; target] in
  let a, b = B.cached_expression st opaque, B.cached_expression st target in
  (match a with
   | A.App (f, _) -> require (f.A.interp = None) "uninterpreted abs acquired a theory tag"
   | _ -> failwith "expected uninterpreted abs");
  require (not (accepted a b || accepted b a)) "uninterpreted abs acquired absolute-value semantics"

let arithmetic_quotient_normalization_transport () =
  let schema = { S.sorts = []; cases = [] } in
  let accepted a b =
    match SP.check_node schema []
      { U.kind = U.RewriteRule; conclusion = U.Equal (a, b); premises = [] } with
    | Some (_, pending) -> Z.equal pending Z.zero
    | None -> false in
  let check expected (name, source, target) =
    let native = parse (context ())
      (Printf.sprintf
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
         (assert (= %s %s))" source target) in
    let st = B.marshal_expressions (B.empty_state ()) native in
    match List.map (B.cached_expression st) native with
    | [A.App (_, [a; b])] ->
      require (accepted a b = expected) ("native quotient normalization mismatch: " ^ name);
      require (accepted b a = expected) ("native reverse quotient normalization mismatch: " ^ name)
    | _ -> failwith ("expected a native quotient equality: " ^ name) in
  List.iter (check true) [
    "constant extraction", "(div (+ x 7) 3)", "(+ 2 (div (+ x 1) 3))";
    "symbolic extraction", "(div (+ (* 6 x) y) 3)", "(+ (* 2 x) (div y 3))";
    "negative extraction", "(div (+ (* 6 x) y) -3)", "(+ (* -2 x) (div y -3))";
    "positive common factor", "(div (* 6 x) 9)", "(div (* 2 x) 3)";
    "polynomial common factor", "(div (+ (* 6 x) 12) 9)", "(div (+ (* 2 x) 4) 3)";
    "right extraction", "(div (+ (* 6 x) y) 3)", "(+ (div y 3) (* 2 x))";
    "negative constant extraction", "(div (+ x 7) -3)", "(+ -2 (div (+ x 1) -3))";
    "negative common factor", "(div (* 6 x) -9)", "(div (* 2 x) -3)";
    "guarded cancellation", "(div (* x y) x)", "(ite (= x 0) (div (* x y) 0) y)";
    "guarded distribution", "(div (+ (* 2 x) (* 2 y)) 2)",
      "(ite (= 2 0) (div (+ (* 2 x) (* 2 y)) 0) (+ x y))";
    "guarded compound divisor", "(div (* (+ x y) z) (+ x y))",
      "(ite (= (+ x y) 0) (div (* (+ x y) z) 0) z)";
    "guarded right factor", "(div (* x y) y)", "(ite (= y 0) (div (* x y) 0) x)";
    "native reversed guard", "(div (* x y) x)", "(ite (= 0 x) (div (* x y) 0) y)";
    "native expanded leaf", "(div (* x y) x)",
      "(ite (= 0 x) (div (* x y) 0) (ite (= 0 x) (div 0 0) (ite (>= x 0) (div y 1) (div (- y) (- 1)))))";
    "expanded forward guard", "(div (* x y) x)",
      "(ite (= x 0) (div (* x y) 0) (ite (= x 0) (div 0 0) (ite (>= x 0) (div y 1) (div (- y) (- 1)))))"
  ];
  List.iter (check false) [
    "zero extraction", "(div (+ x 1) 0)", "(+ 2 (div (+ x 1) 0))";
    "wrong factor", "(div (+ (* 6 x) y) 3)", "(+ (* 3 x) (div y 3))";
    "changed residual divisor", "(div (+ (* 6 x) y) 3)", "(+ (* 2 x) (div y 5))";
    "wrong reduced numerator", "(div (* 6 x) 9)", "(div (* 3 x) 3)";
    "wrong reduced divisor", "(div (* 6 x) 9)", "(div (* 2 x) 2)";
    "zero scaling", "(div (* 0 x) 0)", "(div x 0)";
    "guarded wrong factor", "(div (* x y) x)", "(ite (= x 0) (div (* x y) 0) (+ y 1))";
    "missing cancellation guard", "(div (* x y) x)", "y";
    "invented zero branch", "(div (* x y) x)", "(ite (= x 0) 0 y)";
    "changed zero numerator", "(div (* x y) x)", "(ite (= x 0) (div y 0) y)";
    "changed cancellation guard", "(div (* x y) x)", "(ite (= z 0) (div (* x y) 0) y)";
    "wrong guard constant", "(div (* x y) x)", "(ite (= x 1) (div (* x y) 1) y)";
    "negative scaling factor", "(div (* -6 x) -9)", "(div (* 2 x) 3)";
    "reversed wrong divisor", "(div (* x y) x)", "(ite (= 0 z) (div (* x y) 0) y)";
    "expanded wrong inner guard", "(div (* x y) x)",
      "(ite (= 0 x) (div (* x y) 0) (ite (= 0 z) (div 0 0) (ite (>= x 0) (div y 1) (div (- y) (- 1)))))";
    "expanded wrong negative divisor", "(div (* x y) x)",
      "(ite (= 0 x) (div (* x y) 0) (ite (= 0 x) (div 0 0) (ite (>= x 0) (div y 1) (div (- y) 1))))"
  ]

let concrete_datatype_model () =
  let module V = Z3_Datatype_Value in
  let module S = Z3_Datatype_Signature in
  let c = context () in
  let inputs = parse c
      "(declare-datatypes ((Tree 0) (Forest 0))\
        (((leaf (number Int) (marked Bool)) (branch (children Forest))\
          (fork (left Tree) (right Tree)))\
         ((nil) (cons (first Tree) (rest Forest)))))\
       (declare-const x Tree)(assert (= (leaf 7 true) x))" in
  let root = match N.view_expression (List.hd inputs) with
    | N.Application (_, value :: _) -> Z3native.get_sort c value
    | _ -> failwith "expected a native datatype equality" in
  let schema = N.view_datatypes [root] in
  require (S.valid schema) "native mutually recursive datatype schema was rejected";
  require (List.length schema.S.sorts = 2 && List.length schema.S.cases = 5)
    "native datatype adapter omitted unreferenced or mutually recursive constructors";
  let find name = List.find (fun case -> case.S.constructor.A.decl_name = name) schema.S.cases in
  let leaf, branch, fork, nil, cons =
    find "leaf", find "branch", find "fork", find "nil", find "cons" in
  let sigma = S.signature schema in
  let witness sort = match S.shape_witness sigma sort with
    | Some value -> value | None -> failwith "productive datatype lacked a concrete witness" in
  let number, marked = witness ((A.SortApp (A.IntSymbol, []))), witness ((A.SortApp (A.BoolSymbol, []))) in
  let leaf_value = S.constructor_value schema leaf [number; marked] in
  let nil_value = S.constructor_value schema nil [] in
  let cons_value = S.constructor_value schema cons [leaf_value; nil_value] in
  let fork_value = S.constructor_value schema fork [leaf_value; leaf_value] in
  let branch_value = S.constructor_value schema branch [cons_value] in
  require (V.has_sort sigma leaf.S.constructor.A.range branch_value)
    "valid mutually recursive constructor value was not well sorted";
  require (not (V.has_sort sigma leaf.S.constructor.A.range
      (V.Constructor (leaf.S.constructor, [marked; number]))))
    "datatype carrier accepted swapped heterogeneous fields";
  require (not (V.has_sort sigma leaf.S.constructor.A.range
      (V.Constructor (leaf.S.constructor, [number]))))
    "datatype carrier accepted an incorrect constructor arity";
  require (S.recognizer_value schema fork fork_value &&
           not (S.recognizer_value schema branch fork_value))
    "concrete datatype recognizers did not distinguish constructors";
  (* `S.accessor_value` is ghost since the typed-root G1a change (023988e32) and is not
     extracted. The three selector facts this test used to check at run time (the matched
     field of `branch`, and the argument-dependent wrong-constructor fallback on `leaf` and
     `fork`) are proved with their exact values, and wrong-value mutants refuted, in
     `Z3_Datatype_NativeModelTests.a1_leaf`, `a1_fork`, `a1_branch` and `a1_mutants`, on this
     fixture. *)
  require (V.Constructor (fork.S.constructor, V.fields fork_value) = fork_value)
    "concrete datatype reconstruction failed";
  require (List.for_all (fun sort ->
      let value = witness sort in
      List.exists (fun case ->
          case.S.constructor.A.range = sort && S.recognizer_value schema case value)
        schema.S.cases) schema.S.sorts)
    "a well-sorted datatype value lacked a recognized constructor";
  (match V.descendant [Z.zero; Z.one] branch_value with
   | Some child -> require (child = nil_value && Z.lt (V.size child) (V.size branch_value))
       "recursive datatype subterms did not have smaller finite size"
   | None -> failwith "missing recursive datatype subterm");
  let children = List.hd branch.S.accessors in
  let opaque = { children with A.decl_name = "opaque"; interp = None; int_params = [] } in
  (* `S.interpretation`/`S.application` and `V.evaluate` are ghost since the typed-root G1a
     change (023988e32) and are not extracted. The facts this test used to check at run time
     through the supplied interpretation `other` (canonical constructor and recognizer
     dispatch, the matched `children` field, its argument-dependent fallback on `leaf` and
     `fork`, `opaque` reaching `other`, selector evaluation of `children x` at `fork`, and the
     quantifier evaluated with the supplied interpretation over the reversed typed binders
     [Bool true; Int false]) are proved with their exact values, and wrong-value mutants
     refuted, in `Z3_Datatype_NativeModelTests.a2_*`, `a3_*` and `a4_*`, on this fixture and
     this `other`. The executable dispatch decisions those facts rest on are checked here on
     the native schema itself. *)
  require (List.mem fork.S.constructor sigma &&
           not (List.mem fork.S.recognizer sigma) && not (List.mem branch.S.recognizer sigma) &&
           S.find_recognizer fork.S.recognizer schema.S.cases = Some fork &&
           S.find_recognizer branch.S.recognizer schema.S.cases = Some branch)
    "native constructor or recognizer dispatch was not canonical";
  require (not (List.mem children sigma) &&
           S.find_recognizer children schema.S.cases = None &&
           S.find_accessor children schema.S.cases = Some { S.matched_case = branch; field = Z.zero } &&
           not (List.mem opaque sigma) &&
           S.find_recognizer opaque schema.S.cases = None &&
           S.find_accessor opaque schema.S.cases = None)
    "native selector dispatch lost matching fields or reached an opaque symbol";
  let scope = [leaf.S.constructor.A.range] in
  let expression = A.App (children, [A.Var (Z.zero, leaf.S.constructor.A.range)]) in
  require (Z3_Definition_Syntax.scoped scope expression) "native evaluator fixture is not well sorted";
  let quantified = A.Quantifier (A.Forall_k, [(A.SortApp (A.IntSymbol, [])); (A.SortApp (A.BoolSymbol, []))],
      (A.SortApp (A.BoolSymbol, [])), A.Var (Z.zero, (A.SortApp (A.BoolSymbol, [])))) in
  require (Z3_Definition_Syntax.scoped [] quantified) "native quantifier fixture is not well sorted";
  let forged = { children with A.int_params = [Z.zero; Z.zero; Z.of_int 99] } in
  require (S.find_accessor forged schema.S.cases = None &&
           S.find_recognizer { fork.S.recognizer with A.range = (A.SortApp (A.IntSymbol, [])) }
             schema.S.cases = None)
    "native dispatch admitted invalid accessor indices or recognizer result sorts";
  let st = B.marshal_expressions (B.empty_state ()) inputs in
  (match B.cached_expression st (List.hd inputs) with
   | A.App (_, [A.App (f, _); _]) ->
       require (f = leaf.S.constructor)
         "native schema constructor identity differs from proof-expression identity"
   | _ -> failwith "expected a marshaled constructor");
  let reject cases message = require (not (S.valid { schema with S.cases = cases })) message in
  reject (leaf :: schema.S.cases) "duplicate constructor IDs escaped schema checking";
  reject (List.filter (fun case -> case <> nil) schema.S.cases)
    "unproductive mutually recursive datatype sorts were admitted";
  let replace original changed = List.map (fun case -> if case = original then changed else case)
      schema.S.cases in
  reject (replace leaf { leaf with S.recognizer =
      { leaf.S.recognizer with A.int_params = [Z.zero; Z.zero] } })
    "a recognizer with incorrect constructor ownership was admitted";
  reject (replace leaf { leaf with S.accessors = List.rev leaf.S.accessors })
    "reordered datatype accessors were admitted";
  reject (replace leaf { leaf with S.accessors = [] })
    "missing datatype accessors were admitted";
  let nested = A.ArraySort ([(A.SortApp (A.IntSymbol, []))], leaf.S.constructor.A.range) in
  reject (replace branch { branch with
      S.constructor = { branch.S.constructor with A.domain = [nested] };
      accessors = List.map (fun accessor -> { accessor with A.range = nested }) branch.S.accessors })
    "nested recursive array fields were silently treated as opaque scalars";
  let native_schema source =
    let c = context () in
    let formula = List.hd (parse c source) in
    let root = match N.view_expression formula with
      | N.Application (_, value :: _) -> Z3native.get_sort c value
      | _ -> failwith "expected a native sort fixture" in
    N.view_datatypes [root] in
  List.iter (fun sort ->
      let schema = native_schema
          ("(declare-datatype T ((C) (D)))(declare-const x " ^ sort ^
           ")(assert (= x x))") in
      require (S.valid schema && List.length schema.S.sorts = 1 &&
               List.length schema.S.cases = 2)
        ("datatype signature was not collected through " ^ sort))
    ["(Seq T)"; "(Seq (Seq T))"; "(Array (Seq T) Int)"; "(Seq (Array Int T))"];
  List.iter (fun field ->
      let rejected = try
          ignore (native_schema
            ("(declare-datatype T ((C) (D)))" ^
             "(declare-datatype U ((empty) (node (items " ^ field ^ "))))" ^
             "(declare-const x U)(assert (= x x))"));
          false
        with N.Error message -> message = "Nested datatype sequence fields are not supported" in
      require rejected ("unsupported datatype sequence field was admitted: " ^ field))
    ["(Seq T)"; "(Seq U)"; "(Array Int (Seq T))"; "(Array (Seq T) Int)"]

let malformed_foreign_certificate () =
  let c = context () in
  let conclusion = List.hd (parse c "(assert false)") in
  let view = { N.proof_name = "th-lemma"; premises = []; conclusion;
               farkas = Some [Z.one, Z.zero]; assumed = None; lp_data = None;
               binding = None; instantiations = []; ff_pac = None } in
  match B.native_rule view Z3_Proof_Clause.false_expr with
  | _ -> failwith "malformed foreign certificate was accepted"
  | exception N.Error _ -> ()

let sorted_datatype_checker () =
  let module K = Z3_Proof_Checker in
  let module S = Z3_Datatype_Signature in
  let module DT = Z3_Datatype_Soundness in
  let module R = Z3_Proof_Clause in
  (* A `true` fixture must be fully checked: ACCEPT with no pending obligation. A datatype
     whose constructors all lack fields is an enumeration, and since master #11506 the
     producer proves enumeration-only goals through QF_FD/dt2bv. The sorted checker supports
     none of the datatype-to-bit-vector `rewrite` steps of that route, so such a document is
     only partly checked (or rejected). The `false` fixtures keep the original enumeration
     inputs as dt2bv coverage: every constructor-logic and input-binding control below still
     runs on them, but their verdict is deliberately not pinned, so a checker that later
     certifies them is not a regression. Their certified counterparts give each constructor
     an Int field; the producer then stays on the datatype theory (the exhaustiveness
     refutations are one `th-lemma datatype` over the negated recognizers), and every direct
     control keeps the same shape. *)
  let samples = [
    "exhaustiveness", true,
      "(declare-datatype T ((C (field Int)) (D (other Int))))(declare-const x T)\
       (assert (not ((_ is C) x)))(assert (not ((_ is D) x)))";
    "exhaustiveness-three", true,
      "(declare-datatype T ((C (field Int)) (D (other Int)) (E (third Int))))\
       (declare-const x T)(assert (not ((_ is C) x)))(assert (not ((_ is D) x)))\
       (assert (not ((_ is E) x)))";
    "enumeration-exhaustiveness-dt2bv-coverage", false,
      "(declare-datatype T ((C) (D)))(declare-const x T)\
       (assert (not ((_ is C) x)))(assert (not ((_ is D) x)))";
    "enumeration-exhaustiveness-three-dt2bv-coverage", false,
      "(declare-datatype T ((C) (D) (E)))(declare-const x T)\
       (assert (not ((_ is C) x)))(assert (not ((_ is D) x)))(assert (not ((_ is E) x)))";
    "reconstruction", true,
      "(declare-datatype T ((C (field Int)) (D)))(declare-const x T)\
       (assert ((_ is C) x))(assert (not (= x (C (field x)))))";
    "injectivity", true,
      "(declare-datatype T ((C (field Int)) (D)))\
       (declare-const a Int)(declare-const b Int)\
       (assert (= (C a) (C b)))(assert (not (= a b)))";
    "disjointness", true,
      "(declare-datatype T ((C (field Int)) (D)))(declare-const a Int)\
       (assert (= (C a) D))";
    "conditional-constructor", true,
      "(declare-datatype T ((C) (D)))(declare-const x T)\
       (assert (= x (ite false C D)))(assert (not (= x D)))";
    "symmetric-equality", true,
      "(declare-datatype T ((C (field Int)) (D (other Int))))(declare-const x T)\
       (declare-const y T)(assert (= x (C 0)))(assert (= x y))(assert (not (= y x)))";
    "enumeration-symmetric-equality-dt2bv-coverage", false,
      "(declare-datatype T ((C) (D)))(declare-const x T)(declare-const y T)\
       (assert (= x C))(assert (= x y))(assert (not (= y x)))";
  ] in
  let exhaustiveness_samples = ["exhaustiveness"; "exhaustiveness-three";
    "enumeration-exhaustiveness-dt2bv-coverage"; "enumeration-exhaustiveness-three-dt2bv-coverage"] in
  let three_constructor_samples = ["exhaustiveness-three";
    "enumeration-exhaustiveness-three-dt2bv-coverage"] in
  let int_sort = (A.SortApp (A.IntSymbol, [])) in
  (* A well-sorted instance of a constructor, each field an uninterpreted constant of its
     sort: the direct controls below build constructor equalities from it, so a control that
     expects a rejection cannot pass merely because its constructor application is ill-sorted. *)
  let instance case =
    let field sort =
      if sort <> int_sort then failwith "datatype fixture constructor with a non-Int field";
      A.App ({ A.decl_name = "field-value"; domain = []; range = sort; interp = None;
               int_params = [] }, []) in
    let value = A.App (case.S.constructor, List.map field case.S.constructor.A.domain) in
    require (Z3_Definition_Syntax.scoped [] value) "a datatype constructor instance was not well sorted";
    value in
  List.iter (fun (name, certified, source) ->
      let assertions, proof = unsat source in
      let doc, schema = B.marshal_with_datatypes assertions proof in
      require (schema.S.cases <> [] && S.valid schema) ("invalid sorted schema: " ^ name);
      require (certified || List.for_all (fun case -> case.S.constructor.A.domain = [])
                 schema.S.cases)
        ("a dt2bv coverage fixture is not an enumeration: " ^ name);
      if List.mem name exhaustiveness_samples then (
        let last = List.hd (List.rev doc.PS.assertions) in
        let premises = List.filter (fun e -> e <> last) doc.PS.assertions in
        let tester, subject = match last with
          | A.App (_, [A.App (f, [a])]) -> f, a
          | _ -> failwith "expected a negated datatype recognizer" in
        let conclusion = A.App (tester, [subject]) in
        require (Z3_Datatype_Soundness.exhaustiveness_from schema premises conclusion)
          "remaining constructor was not inferred from negative recognizers";
        require (not (Z3_Datatype_Soundness.exhaustiveness_from schema [] conclusion))
          "constructor was inferred without exclusions";
        let other = match subject with
          | A.App (f, []) -> A.App ({ f with A.decl_name = f.A.decl_name ^ ":other" }, [])
          | _ -> failwith "expected a nullary datatype subject" in
        require (not (Z3_Datatype_Soundness.exhaustiveness_from schema premises (A.App (tester, [other]))))
          "constructor exclusions were transferred to another subject";
        let conclusion = A.App (tester, [other]) in
        let equation = R.mk_eq_expr subject other in
        List.iter (fun facts ->
          require (DT.consequence schema facts conclusion)
            "constructor exclusions were not transported across equality")
          [equation :: premises; List.rev (R.mk_eq_expr other subject :: premises)];
        require (not (DT.consequence schema premises conclusion))
          "constructor exclusions were transported without equality";
        let fake_equation = match equation with
          | A.App (f, args) -> A.App ({ f with A.interp = None }, args)
          | _ -> failwith "expected an equality" in
        require (not (DT.consequence schema (fake_equation :: premises) conclusion))
          "an uninterpreted equality lookalike transported exclusions";
        let fake_premises = List.map (function
          | A.App (f, args) -> A.App ({ f with A.interp = None }, args)
          | e -> e) premises in
        require (not (DT.consequence schema (equation :: fake_premises) conclusion))
          "uninterpreted negation lookalikes excluded constructors";
        let unrelated = match other with
          | A.App (f, []) -> A.App ({ f with A.decl_name = f.A.decl_name ^ ":unrelated" }, [])
          | _ -> failwith "expected a nullary datatype subject" in
        require (not (DT.consequence schema
          (R.mk_eq_expr subject unrelated :: premises) conclusion))
          "an unrelated equality transported constructor exclusions";
        let case = match S.find_recognizer tester schema.S.cases with
          | Some c -> c
          | None -> failwith "missing recognizer case" in
        let negative = R.mk_not_expr (A.App (tester, [subject])) in
        let witness = instance case in
        List.iter (fun facts ->
          require (DT.consequence schema facts R.false_expr)
            "constructor equality did not conflict with its negative recognizer")
          [[negative; R.mk_eq_expr witness subject];
           [R.mk_eq_expr subject witness; negative]];
        require (not (DT.consequence schema [negative] R.false_expr))
          "a negative recognizer conflicted without constructor equality";
        require (not (DT.consequence schema [R.mk_eq_expr witness subject] R.false_expr))
          "constructor equality conflicted without a negative recognizer";
        let alternative = List.find (fun c -> c.S.constructor <> case.S.constructor) schema.S.cases in
        require (not (DT.consequence schema
          [negative; R.mk_eq_expr (instance alternative) subject] R.false_expr))
          "a constructor conflicted with a different negative recognizer";
        require (DT.consequence schema
          [R.mk_not_expr (A.App (alternative.S.recognizer, [subject]));
           R.mk_eq_expr (instance alternative) subject] R.false_expr)
          "a constructor did not conflict with its own negative recognizer";
        if List.mem name three_constructor_samples then
          (require (not (DT.exhaustiveness_from schema [List.hd premises]
            (A.App (tester, [subject]))))
            "constructor was inferred without excluding every alternative";
           require (not (DT.consequence schema [equation; List.hd premises] conclusion))
             "equality transport ignored an unexcluded third constructor"));
      if name = "reconstruction" then (
        match doc.PS.assertions with
        | [guard; A.App (_, [A.App (_, [subject; witness])])] ->
          require (DT.consequence schema
            [R.mk_not_expr guard; R.mk_eq_expr witness subject] R.false_expr)
            "a non-nullary constructor equality did not conflict with its negative recognizer"
        | _ -> failwith "expected a recognizer and negated reconstruction equality");
      let result = K.check_document schema doc in
      require (not certified || result = Some Z.zero)
        ("sorted datatype proof remained unchecked: " ^ name ^
         (match result with None -> " (rejected)" | Some n -> " (pending " ^ Z.to_string n ^ ")"));
      require (K.diagnostic_result (K.diagnose_document schema doc) = result)
        ("sorted diagnostics disagree: " ^ name);
      List.iter (fun fixture ->
          let actual, diagnostic = K.check_document_diagnosed schema fixture in
          require (actual = K.check_document schema fixture &&
                   diagnostic = K.diagnose_document schema fixture)
            ("single-pass sorted checking changed a verdict or diagnostic: " ^ name))
        [doc;
         { doc with PS.assertions = [] };
         { doc with PS.root = Z.minus_one };
         { doc with PS.entries = [
             { PS.rule = US.Unverified "th-lemma"; formula = Z3_Proof_Clause.false_expr;
               premise_ids = [] }]; root = Z.zero }];
      require (K.check_document schema { doc with PS.assertions = [] } <> Some Z.zero)
        ("sorted checker ignored original input binding: " ^ name);
      require (K.check_document schema { doc with PS.entries = [
        { PS.rule = US.Hypothesis; formula = Z3_Proof_Clause.false_expr; premise_ids = [] }];
        root = Z.zero } = None) "sorted checker admitted an open root hypothesis";
      require (K.check_document schema { doc with PS.entries = [
        { PS.rule = US.Unverified "th-lemma"; formula = Z3_Proof_Clause.false_expr;
          premise_ids = [] }]; root = Z.zero } = Some Z.one)
        "sorted checker treated an unsupported claim as certified";
      let omitted = { schema with S.cases = List.tl schema.S.cases } in
      require (K.check_document omitted doc <> Some Z.zero)
        ("sorted checker accepted an incomplete referenced signature: " ^ name)) samples;
  require (N.solve
      "(declare-datatype T ((C (field Int)) (D (other Int))))\
       (assert (not (= (field (D 0)) (field (D 1)))))" Z.zero = N.Sat)
    "wrong-constructor selectors were incorrectly forced to a shared default"

let sorted_integer_farkas () =
  let module K = Z3_Proof_Checker in
  let module AR = Z3_Arith_Soundness in
  let module R = Z3_Proof_Clause in
  let c = context () in
  let native = parse c
    "(declare-datatype T ((C (field Int))))(declare-const t T)\
     (declare-const r Real)(declare-const p Bool)\
     (assert (> (field t) 0))(assert (< (field t) 1))\
     (assert (> r 0.0))(assert (< r 0.0))(assert p)\
     (assert (<= (field t) 0))(assert (>= (field t) 0))\
     (assert (not (>= (field t) 0)))(assert (<= (field t) (- 1)))\
     (assert (<= (field t) (- 2)))\
     (assert (not (<= (field t) 0)))(assert (>= (field t) 1))" in
  let st = B.marshal_expressions (B.empty_state ()) native in
  let schema = N.view_datatypes st.B.retained_sorts in
  let expressions = List.map (B.cached_expression st) native in
  let x, y, real_x, real_y, p, le, ge, neg_ge, le_minus_one, le_minus_two, neg_le, ge_one =
    match expressions with
    | [x; y; real_x; real_y; p; le; ge; neg_ge; le_minus_one; le_minus_two; neg_le; ge_one] ->
      x, y, real_x, real_y, p, le, ge, neg_ge, le_minus_one, le_minus_two, neg_le, ge_one
    | _ -> failwith "expected integer Farkas regression formulas" in
  let one = Z.one, Z.one in
  let zero = Z.zero, Z.one in
  let check expected formulas weights =
    require (AR.check_contradiction formulas weights = expected)
      "unexpected sorted integer Farkas certificate verdict" in
  check true [true, x; true, y] [one; one];
  check true [true, x; true, y] [Z.one, Z.of_int 2; Z.one, Z.of_int 2];
  check false [true, x; true, y] [one; zero];
  check false [true, x; true, y] [one];
  check false [true, x; true, y] [one; one; one];
  check false [true, real_x; true, real_y] [one; one];
  check true [true, x; true, y; true, real_x; false, p] [one; one; zero; zero];
  check false [true, le; true, ge] [one; one];
  let fake = match x with
    | A.App (f, args) -> A.App ({ f with A.interp = None }, args)
    | _ -> failwith "expected an integer comparison" in
  check false [true, fake; true, y] [one; one];
  check false (List.init 5000 (fun _ -> true, p)) (List.init 5000 (fun _ -> zero));
  (* polarity: the negated strict lower bound (field t) <= 0 with (field t) < 1 is satisfiable *)
  check false [false, x; true, y] [one; one];
  (* cancellation: (field t) > 0 and (field t) <= 0 sum to 0 > 0 *)
  check true [true, x; true, le] [one; one];
  (* the 4096-node expression budget, at its boundary: x and y have 4 nodes each, p one *)
  let padded n = [true, x; true, y] @ List.init n (fun _ -> true, p) in
  let padded_weights n = [one; one] @ List.init n (fun _ -> zero) in
  check true (padded 4088) (padded_weights 4088);
  check false (padded 4089) (padded_weights 4089);
  let fact formula =
    { US.conclusion = Option.get (US.classify_fact formula); hypotheses = [p] } in
  let node =
    { US.kind = US.ArithmeticFarkas [one; one];
      conclusion = Option.get (US.classify_fact R.false_expr);
      premises = [fact x; fact y] } in
  require (K.arithmetic_farkas node) "typed Farkas dispatch did not replay the certificate";
  (match K.check_node schema [] node with
   | Some (result, pending) ->
       require (Z.equal pending Z.zero && result.US.hypotheses = [p])
         "typed Farkas lost inherited hypotheses or retained an obligation"
   | None -> failwith "typed Farkas rejected well-sorted premises");
  let bridge premise conclusion =
    { node with US.conclusion = Option.get (US.classify_fact conclusion); premises = [fact premise] } in
  List.iter (fun (premise, conclusion) ->
      let bridge_node = bridge premise conclusion in
      require (K.arithmetic_farkas bridge_node) "integer-bound bridge was not replayed";
      match K.check_node schema [] bridge_node with
      | Some (result, pending) ->
        require (Z.equal pending Z.zero && result.US.hypotheses = [p])
          "integer-bound bridge lost hypotheses or retained an obligation"
      | None -> failwith "integer-bound bridge was rejected")
    [neg_ge, le_minus_one; neg_le, ge_one];
  require (not (K.arithmetic_farkas (bridge neg_ge le_minus_two)))
    "integer-bound bridge accepted an invalid stronger bound";
  let fake_or = A.App
    ({ A.decl_name = "or"; domain = [A.bool_sort; A.bool_sort];
       range = A.bool_sort; interp = None; int_params = [] }, [le; ge]) in
  require (not (K.arithmetic_farkas
    { node with US.conclusion = Option.get (US.classify_fact fake_or); premises = [] }))
    "typed Farkas treated an uninterpreted or lookalike as a clause";
  (* signed conclusion literals: a negated literal of the conclusion is assumed positive, from one premise
     or from a canonical two-literal clause with no premise *)
  let negated e = R.mk_not_expr e in
  require (K.arithmetic_farkas
    { node with US.conclusion = Option.get (US.classify_fact (negated y)); premises = [fact x] })
    "typed Farkas ignored a negated conclusion literal";
  let clause = A.App
    ({ A.decl_name = "or"; domain = [A.bool_sort; A.bool_sort];
       range = A.bool_sort; interp = Some Z3_Ast_Tags.op_or; int_params = [] }, [negated x; negated y]) in
  require (K.arithmetic_farkas
    { node with US.conclusion = Option.get (US.classify_fact clause); premises = [] })
    "typed Farkas ignored the literals of a conclusion clause";
  require (not (K.arithmetic_farkas
    { node with US.conclusion = Option.get (US.classify_fact y); premises = [fact x] }))
    "typed Farkas accepted a positive conclusion literal as an assumption"

(* Typed Int/Real Farkas replay (Z3_Arith_Real_Linear.check_numeric_contradiction and the dispatch
   K.real_farkas, tried after the unchanged Int path): marshalled native expressions, exact supplied
   weights. Real strict bounds stay strict (0 < x < 1 is satisfiable at x = 1/2), a zero weight never
   supplies strictness, the weights must cancel, and a counterfeit operator, a same-spelled distinct
   constant, a dropped premise or a datatype named Real are refused; a negative inequality weight is
   read as its magnitude, as on the Int path. A real producer proof of x > 0, x <= 0 is certified on
   the Sorted route. *)
let sorted_real_farkas () =
  let module K = Z3_Proof_Checker in
  let module LIN = Z3_Arith_Real_Linear in
  let module AR = Z3_Arith_Soundness in
  let module R = Z3_Proof_Clause in
  let c = context () in
  let native = parse c
    "(declare-const x Real)(declare-const y Real)(declare-const n Int)\
     (assert (> x 0.0))(assert (<= x 0.0))(assert (< 0.0 x))(assert (< x 1.0))\
     (assert (< x y))(assert (<= y x))(assert (<= x y))\
     (assert (> (to_real n) 0.0))(assert (<= n 0))" in
  let st = B.marshal_expressions (B.empty_state ()) native in
  let schema = N.view_datatypes st.B.retained_sorts in
  let expressions = List.map (B.cached_expression st) native in
  let pos, nonpos, low, high, lt, ge_rev, le, mixed_pos, int_nonpos = match expressions with
    | [a; b; c; d; e; f; g; h; i] -> a, b, c, d, e, f, g, h, i
    | _ -> failwith "expected Real Farkas regression formulas" in
  let w n d = Z.of_int n, Z.of_int d in
  let one = w 1 1 in
  let check expected formulas weights =
    require (LIN.check_numeric_contradiction schema (List.map (fun e -> true, e) formulas) weights = expected)
      "unexpected typed Real Farkas certificate verdict" in
  check true [pos; nonpos] [one; one];
  check false [low; high] [one; one];
  check false [low; high] [w 2 3; w 2 3];
  check true [lt; ge_rev] [one; one];
  check false [le; ge_rev] [one; one];
  check false [lt; ge_rev] [w 0 1; one];
  check true [lt; ge_rev] [w 1 2; w 2 4];
  check false [lt; ge_rev] [w 1 2; w 3 7];
  check false [pos; nonpos] [w 2 1; one];
  check true [lt; ge_rev] [w (-1) 2; w 1 2];
  check false [pos] [one];
  check true [mixed_pos; int_nonpos] [one; one];
  require (not (AR.check_contradiction [true, pos; true, nonpos] [one; one]))
    "the Int Farkas path accepted Real literals";
  let rename f e = match e with A.App (g, args) -> A.App (f g, args) | _ -> failwith "expected an application" in
  check false [rename (fun g -> { g with A.interp = None }) pos; nonpos] [one; one];
  let real_sort, twin = match nonpos with
    | A.App (g, [A.App (k, []); zero]) ->
        k.A.range, A.App (g, [A.App ({ k with A.int_params = [Z.of_int 7] }, []); zero])
    | _ -> failwith "expected x <= 0" in
  check false [pos; twin] [one; one];
  let fact formula = { US.conclusion = Option.get (US.classify_fact formula); hypotheses = [] } in
  let node weights premises =
    { US.kind = US.ArithmeticFarkas weights; conclusion = Option.get (US.classify_fact R.false_expr);
      premises = List.map fact premises } in
  require (K.real_farkas schema (node [one; one] [pos; nonpos]) &&
           not (K.arithmetic_farkas (node [one; one] [pos; nonpos])))
    "typed Real Farkas dispatch did not replay the certificate";
  (match K.check_node schema [] (node [one; one] [pos; nonpos]) with
   | Some (_, pending) -> require (Z.equal pending Z.zero) "typed Real Farkas retained an obligation"
   | None -> failwith "typed Real Farkas rejected well-sorted premises");
  (match K.check_node schema [] (node [one; one] [low; high]) with
   | Some (_, pending) -> require (Z.gt pending Z.zero) "satisfiable Real bounds were refuted"
   | None -> failwith "typed Real Farkas rejected well-sorted premises");
  let real_box = { A.decl_name = "real-box"; domain = []; range = real_sort;
                   interp = Some Z3_Datatype_Syntax.op_constructor; int_params = [Z.zero; Z.zero; Z.zero] } in
  let is_real_box = { A.decl_name = "is-real-box"; domain = [real_sort]; range = A.bool_sort;
                      interp = Some Z3_Datatype_Syntax.op_recognizer; int_params = [Z.zero; Z.zero] } in
  let real_datatype = { Z3_Datatype_Signature.sorts = [real_sort];
                        cases = [{ Z3_Datatype_Signature.constructor = real_box; recognizer = is_real_box;
                                   accessors = [] }] } in
  require (Z3_Datatype_Signature.valid real_datatype) "the Real datatype schema is not a checked schema";
  require (not (K.real_farkas real_datatype (node [one; one] [pos; nonpos])))
    "typed Real Farkas ignored a datatype named Real";
  let assertions, proof = unsat "(declare-const x Real)(assert (> x 0.0))(assert (<= x 0.0))" in
  let doc, schema = B.marshal_with_datatypes assertions proof in
  require (K.check_document_epsilon schema doc = Some Z.zero)
    "the producer's Real Farkas refutation was not certified on the Sorted route"

let sorted_integer_unit_consequences () =
  let module K = Z3_Proof_Checker in
  let module R = Z3_Proof_Clause in
  let check expected header facts goal =
    let c = context () in
    let native = parse c (header ^ facts ^ "(assert " ^ goal ^ ")(assert (not " ^ goal ^ "))(assert false)") in
    let st = B.marshal_expressions (B.empty_state ()) native in
    let schema = N.view_datatypes st.B.retained_sorts in
    let expressions = List.map (B.cached_expression st) native in
    let count = List.length expressions - 3 in
    let premises = List.filteri (fun i _ -> i < count) expressions in
    let conclusion = List.nth expressions count in
    let negative = List.nth expressions (count + 1) in
    let assertions = premises @ [negative] in
    let entries = List.map (fun formula -> { PS.rule = US.Asserted; formula; premise_ids = [] }) assertions in
    let step = { PS.rule = US.Unverified "arith/lp-integer-tighten"; formula = conclusion;
                 premise_ids = List.mapi (fun i _ -> Z.of_int i) premises } in
    let root = { PS.rule = US.UnitResolution; formula = R.false_expr;
                 premise_ids = [Z.of_int count; Z.of_int (count + 1)] } in
    let doc = { PS.declarations = st.B.all_declarations; expressions = st.B.all_expressions;
                assertions; entries = entries @ [step; root]; root = Z.of_int (count + 2) } in
    require (K.check_document_epsilon schema doc = Some (if expected then Z.zero else Z.one))
      "unexpected integer unit-consequence verdict";
    if expected then (
      require (K.check_document_epsilon schema { doc with PS.assertions = [] } = None)
        "unit consequence accepted missing original assertions";
      let node = { US.kind = step.PS.rule; conclusion = US.Holds conclusion;
                   premises = List.map (fun e -> { US.conclusion = US.Holds e; hypotheses = [List.hd premises] }) premises } in
      match K.check_node schema [] node with
      | Some (fact, n) ->
        require (Z.equal n Z.zero && fact.US.hypotheses = [List.hd premises])
          "unit consequence dropped an inherited hypothesis"
      | None -> failwith "unit consequence node rejected")
  in
  let header = "(declare-sort T 0)(declare-const a T)(declare-fun f (T) Int)" in
  check true header "(assert true)(assert (< (* 1 (f a)) 0))" "(<= (* 1 (f a)) (- 1))";
  check false header "(assert true)" "(<= (* 1 (f a)) (- 1))";
  check false header "(assert true)(assert (< (* 1 (f a)) 0))" "(<= (* 1 (f a)) (- 2))";
  check true "(declare-const x Int)" "(assert (> x 0))" "(>= x 1)";
  check false "(declare-const x Int)" "(assert (>= x 0))" "(>= x 1)";
  check false "(declare-const x Real)" "(assert (< x 0.0))" "(<= x (- 1.0))"

let check_sorted_product_clause ?(int_kernel_refuses=false) ?(equality_judgment=false) expected rule header facts goal =
  let module K = Z3_Proof_Checker in
  let module R = Z3_Proof_Clause in
  let c = context () in
  let native = parse c (header ^ facts ^ "(assert " ^ goal ^ ")(assert (not " ^ goal ^ "))") in
  let st = B.marshal_expressions (B.empty_state ()) native in
  let schema = N.view_datatypes st.B.retained_sorts in
  let expressions = List.map (B.cached_expression st) native in
  let count = List.length expressions - 2 in
  let premises = List.filteri (fun i _ -> i < count) expressions in
  let conclusion = List.nth expressions count in
  let negative = List.nth expressions (count + 1) in
  let assertions = premises @ [negative] in
  let entries = List.map (fun formula -> { PS.rule = US.Asserted; formula; premise_ids = [] }) assertions in
  let step = { PS.rule = rule; formula = conclusion;
               premise_ids = List.mapi (fun i _ -> Z.of_int i) premises } in
  let root = { PS.rule = US.UnitResolution; formula = R.false_expr;
               premise_ids = [Z.of_int count; Z.of_int (count + 1)] } in
  let doc = { PS.declarations = st.B.all_declarations; expressions = st.B.all_expressions;
              assertions; entries = entries @ [step; root]; root = Z.of_int (count + 2) } in
  let actual = K.check_document_epsilon schema doc in
  let expected_pending = if expected then Z.zero else Z.one in
  let matches = match actual with
    | Some pending -> Z.equal pending expected_pending
    | None -> false in
  let rule_name = match rule with
    | US.Unverified name -> name
    | US.ArithmeticFarkas _ -> "arith/farkas"
    | US.LemmaRule -> "lemma"
    | _ -> "other" in
  let actual_pending = match actual with
    | Some pending -> Z.to_string pending
    | None -> "unchecked" in
  require matches (Printf.sprintf
    "unexpected product-clause verdict: rule=%s facts=%s goal=%s expected_pending=%s actual_pending=%s"
    rule_name facts goal (Z.to_string expected_pending) actual_pending);
  if expected then (
    require (K.check_document_epsilon schema { doc with PS.assertions = [] } = None)
      "product clause accepted missing original assertions";
    let judgment = if equality_judgment then
        match US.classify_fact conclusion with
        | Some (US.Equal _ as j) | Some (US.Observational _ as j) -> j
        | _ -> failwith "expected a native equality judgment"
      else US.Holds conclusion in
    let node = { US.kind = rule; conclusion = judgment;
                 premises = List.map (fun e -> { US.conclusion = US.Holds e; hypotheses = [negative] }) premises } in
    if int_kernel_refuses then
      require (not (K.integer_product_clause premises conclusion))
        "Real product control unexpectedly passed the Int kernel";
    if K.real_node schema node then
      require (K.needs_real_semantics schema doc.PS.entries)
        "Real product consequence omitted its model-law requirement";
    match K.check_node schema [] node with
    | Some (fact, n) ->
      require (Z.equal n Z.zero && fact.US.hypotheses = (if premises = [] then [] else [negative]))
        "product clause dropped an inherited hypothesis"
    | None -> failwith "product-clause node rejected")

let sorted_integer_product_clauses () =
  let check = check_sorted_product_clause in
  let header = "(declare-const x Int)(declare-const y Int)(declare-const z Int)" in
  let clause = "(or (not (>= x 0)) (not (>= y 0)) (>= (* x y) 0))" in
  check true (US.Unverified "th-lemma") header "" clause;
  check true (US.Unverified "assumed:nlsat") header "" clause;
  check true (US.ArithmeticFarkas []) header "" clause;
  check false US.LemmaRule header "" clause;
  check false (US.Unverified "assumed:nlsat") header ""
    "(or (not (>= x 0)) (not (>= y 0)) (>= (* x y) 1))";
  check false (US.Unverified "th-lemma") header ""
    "(or (not (>= x 0)) (>= (* x y) 0))";
  check false (US.ArithmeticFarkas []) header ""
    "(or (not (>= x 0)) (not (>= y 0)) (>= (* x z) 0))";
  check true (US.Unverified "arith/lp-monomial-interval") header "(assert (>= x 0))"
    "(or (not (>= y 0)) (>= (* x y) 0))";
  check true (US.Unverified "unrecognized-product") header "(assert (>= x 0))(assert (>= y 0))"
    "(>= (* x y) 0)";
  check false (US.Unverified "unrecognized-product") header "(assert (>= x 0))"
    "(>= (* x y) 0)";
  check ~int_kernel_refuses:true true (US.Unverified "th-lemma") "(declare-const x Real)(declare-const y Real)" ""
    "(or (not (>= x 0.0)) (not (>= y 0.0)) (>= (* x y) 0.0))"

let sorted_integer_zero_products () =
  let check = check_sorted_product_clause in
  let header = "(declare-const x Int)(declare-const y Int)(declare-const z Int)" in
  let zero = "(assert (<= x 0))(assert (>= x 0))" in
  let conflict = zero ^ "(assert (> (* x y) 0))" in
  check true (US.Unverified "th-lemma") header conflict "false";
  check false (US.ArithmeticFarkas []) header conflict "false";
  check true (US.Unverified "arith/lp-monomial-interval") header zero "(<= (* x y) 0)";
  check true (US.Unverified "arith/lp-monomial-interval") header zero "(>= (* y x) 0)";
  check true (US.Unverified "assumed:nlsat") header "" "(or (not (= x 0)) (<= (* x y) 0))";
  check false US.LemmaRule header "" "(or (not (= x 0)) (<= (* x y) 0))";
  check false (US.Unverified "arith/lp-monomial-interval") header "(assert (<= x 0))" "(<= (* x y) 0)";
  check false (US.Unverified "arith/lp-monomial-interval") header "(assert (>= x 0))" "(<= (* x y) 0)";
  check false (US.Unverified "arith/lp-monomial-interval") header zero "(<= (* z y) 0)";
  check false (US.Unverified "assumed:nlsat")
    (header ^ "(declare-fun fake_mul (Int Int) Int)") zero "(<= (fake_mul x y) 0)";
  check ~int_kernel_refuses:true true (US.Unverified "arith/lp-monomial-interval")
    "(declare-const x Real)(declare-const y Real)"
    "(assert (<= x 0.0))(assert (>= x 0.0))" "(<= (* x y) 0.0)"

let sorted_integer_constant_products () =
  let check = check_sorted_product_clause in
  let header = "(declare-const x Int)(declare-const y Int)(declare-const z Int)" in
  let fixed k = "(assert (<= x " ^ k ^ "))(assert (>= x " ^ k ^ "))" in
  let scaled k = if k = "1" then "y" else "(* " ^ k ^ " y)" in
  List.iter (fun k ->
    check true (US.Unverified "arith/lp-monomial-interval") header (fixed k)
      ("(<= (* x y) " ^ scaled k ^ ")");
    check true (US.Unverified "arith/lp-monomial-interval") header (fixed k)
      ("(>= (* y x) " ^ scaled k ^ ")"))
    ["1"; "(- 1)"; "2"; "340282366920938463463374607431768211456"];
  let conflict = fixed "2" ^ "(assert (> (* x y) (* 2 y)))" in
  check true (US.Unverified "th-lemma") header conflict "false";
  check false (US.ArithmeticFarkas []) header conflict "false";
  let clause = "(or (not (= x 2)) (<= (* x y) (* 2 y)))" in
  check true (US.Unverified "assumed:nlsat") header "" clause;
  check true (US.ArithmeticFarkas []) header "" clause;
  check false US.LemmaRule header "" clause;
  check false (US.Unverified "arith/lp-monomial-interval") header "(assert (<= x 2))" "(<= (* x y) (* 2 y))";
  check false (US.Unverified "arith/lp-monomial-interval") header "(assert (>= x 2))" "(<= (* x y) (* 2 y))";
  check false (US.Unverified "arith/lp-monomial-interval") header (fixed "2") "(<= (* x y) (* 3 y))";
  check false (US.Unverified "arith/lp-monomial-interval") header (fixed "2") "(<= (* z y) (* 2 y))";
  check false (US.Unverified "assumed:nlsat")
    (header ^ "(declare-fun fake_mul (Int Int) Int)") (fixed "2") "(<= (fake_mul x y) (* 2 y))";
  check ~int_kernel_refuses:true true (US.Unverified "arith/lp-monomial-interval")
    "(declare-const x Real)(declare-const y Real)"
    "(assert (<= x 2.0))(assert (>= x 2.0))" "(<= (* x y) (* 2.0 y))"

let sorted_integer_product_equalities () =
  let check = check_sorted_product_clause in
  let rule = US.Unverified "arith/lp-monomial-substitute" in
  let header = "(declare-const x Int)(declare-const y Int)(declare-const z Int)" in
  let fixed k = "(assert (<= x " ^ k ^ "))(assert (>= x " ^ k ^ "))" in
  List.iter (fun k ->
    let scaled = if k = "1" then "y" else "(* " ^ k ^ " y)" in
    check true rule header (fixed k) ("(= (* x y) " ^ scaled ^ ")");
    check true rule header (fixed k) ("(= " ^ scaled ^ " (* y x))"))
    ["0"; "1"; "(- 1)"; "2"];
  check true (US.Unverified "th-lemma") header (fixed "2") "(= (* x y) (* 2 y))";
  check true (US.ArithmeticFarkas []) header (fixed "2") "(= (* x y) (* 2 y))";
  check false US.LemmaRule header (fixed "2") "(= (* x y) (* 2 y))";
  check false rule header "(assert (>= x 2))" "(= (* x y) (* 2 y))";
  check false rule header "(assert (<= x 2))" "(= (* x y) (* 2 y))";
  check false rule header (fixed "2") "(= (* x y) (* 3 y))";
  check false rule header (fixed "2") "(= (* z y) (* 2 y))";
  check false rule header "(assert (>= x 0))(assert (>= y 0))" "(= (* x y) 0)";
  check false rule header "(assert (<= x 0))(assert (>= y 0))" "(= (* x y) 0)";
  check false rule (header ^ "(declare-fun fake_mul (Int Int) Int)") (fixed "2")
    "(= (fake_mul x y) (* 2 y))";
  let c = context () in
  let native = parse c "(declare-const x Real)(assert (= x x))" in
  let st = B.marshal_expressions (B.empty_state ()) native in
  require (not (Z3_Proof_Checker.integer_product_equality [] (B.cached_expression st (List.hd native))))
    "Real equality unexpectedly passed the Int product-equality kernel"

let sorted_integer_product_equality_clauses () =
  let check = check_sorted_product_clause in
  let header = "(declare-const x Int)(declare-const y Int)(declare-const z Int)" in
  let clause = "(or (= (* x y) (* 2 y)) (not (<= x 2)) (not (>= x 2)))" in
  check true (US.Unverified "th-lemma") header "" clause;
  check true (US.ArithmeticFarkas []) header "" clause;
  check true (US.Unverified "assumed:nlsat") header "(assert true)"
    "(or (not (>= x 2)) (= (* 2 y) (* y x)) (not (<= x 2)))";
  check true (US.Unverified "th-lemma") header ""
    "(or (= (* x y) (* 2 y)) (not (<= x 2)) (= (* x y) (* 2 y)) (not (>= x 2)))";
  check false US.LemmaRule header "" clause;
  check false (US.Unverified "th-lemma") header ""
    "(or (= (* x y) (* 2 y)) (not (<= x 3)) (not (>= x 2)))";
  check false (US.Unverified "th-lemma") header ""
    "(or (= (* x y) (* 2 y)) (<= x 2) (not (>= x 2)))";
  check false (US.Unverified "th-lemma") header ""
    "(or (= (* z y) (* 2 y)) (not (<= x 2)) (not (>= x 2)))";
  check false (US.Unverified "th-lemma") (header ^ "(declare-fun fake_mul (Int Int) Int)") ""
    "(or (= (fake_mul x y) (* 2 y)) (not (<= x 2)) (not (>= x 2)))";
  check false (US.Unverified "th-lemma") header
    (String.concat "" (List.init 28 (fun _ -> "(assert true)"))) clause;
  check_sorted_product_clause ~int_kernel_refuses:true true (US.Unverified "th-lemma")
    "(declare-const x Real)(declare-const y Real)" ""
    "(or (= (* x y) (* 2.0 y)) (not (<= x 2.0)) (not (>= x 2.0)))"

let sorted_integer_congruent_products () =
  let check = check_sorted_product_clause in
  let rule = US.Unverified "th-lemma" in
  let header = "(declare-const x Int)(declare-const y Int)(declare-const z Int)(declare-const w Int)" in
  let guards =
    "(not (<= (+ y (* (- 1) w)) 0)) (not (>= (+ y (* (- 1) w)) 0)) \
     (not (<= (+ w (* (- 1) z)) 0)) (not (>= (+ w (* (- 1) z)) 0))" in
  let clause = "(or (= (+ (* x y) (* (- 1) (* x z))) 0) " ^ guards ^ ")" in
  check true rule header "" clause;
  check true rule header ""
    ("(or (= (+ (* y x) (* (- 1) (* z x))) 0) " ^ guards ^ ")");
  check true (US.ArithmeticFarkas []) header "" clause;
  check true (US.Unverified "unrecognized-product") header "" clause;
  check false US.LemmaRule header "" clause;
  check false rule header ""
    "(or (= (+ (* x y) (* (- 1) (* x z))) 0) (not (<= y w)) (not (<= w z)))";
  check false rule header ""
    ("(or (= (+ (* x y) (* (- 1) (* w z))) 0) " ^ guards ^ ")");
  check false rule (header ^ "(declare-fun fake_mul (Int Int) Int)") ""
    ("(or (= (+ (fake_mul x y) (* (- 1) (fake_mul x z))) 0) " ^ guards ^ ")");
  let c = context () in
  let native = parse c (header ^ "(assert " ^ clause ^ ")(assert (not " ^ clause ^ "))") in
  let st = B.marshal_expressions (B.empty_state ()) native in
  let schema = N.view_datatypes st.B.retained_sorts in
  let conclusion = B.cached_expression st (List.hd native) in
  let negative = B.cached_expression st (List.nth native 1) in
  let doc = {
    PS.declarations = st.B.all_declarations; expressions = st.B.all_expressions;
    assertions = [negative];
    entries = [
      { PS.rule = US.Asserted; formula = negative; premise_ids = [] };
      { PS.rule = rule; formula = conclusion; premise_ids = [Z.one] };
      { PS.rule = US.UnitResolution; formula = R.false_expr; premise_ids = [Z.zero; Z.one] }];
    root = Z.of_int 2
  } in
  require (SP.check_document_epsilon schema doc = None)
    "congruent-product certificate accepted a self-referencing premise"

let sorted_real_product_equality_clauses () =
  let check = check_sorted_product_clause ~int_kernel_refuses:true in
  let header = "(declare-const x Real)(declare-const y Real)(declare-const z Real)" in
  let clause = "(or (= (* x y) (* 2.0 y)) (not (<= x 2.0)) (not (>= x 2.0)))" in
  check true (US.Unverified "th-lemma") header "" clause;
  check true (US.ArithmeticFarkas []) header "" clause;
  check true (US.Unverified "assumed:nlsat") header "(assert true)"
    "(or (not (>= x 2.0)) (= (* 2.0 y) (* y x)) (not (<= x 2.0)))";
  check true (US.Unverified "th-lemma") header ""
    "(or (= (* x y) (* 2.0 y)) (not (<= x 2.0)) (= (* x y) (* 2.0 y)) (not (>= x 2.0)))";
  check true (US.Unverified "th-lemma") header ""
    "(or (= (* x (/ y z)) (* 2.0 (/ y z))) (not (<= x 2.0)) (not (>= x 2.0)))";
  check false US.LemmaRule header "" clause;
  check false (US.Unverified "th-lemma") header ""
    "(or (= (* x y) (* 2.0 y)) (not (<= x 3.0)) (not (>= x 2.0)))";
  check false (US.Unverified "th-lemma") header ""
    "(or (= (* x y) (* 2.0 y)) (<= x 2.0) (not (>= x 2.0)))";
  check false (US.Unverified "th-lemma") header ""
    "(or (= (* z y) (* 2.0 y)) (not (<= x 2.0)) (not (>= x 2.0)))";
  check false (US.Unverified "th-lemma") (header ^ "(declare-fun fake_mul (Real Real) Real)") ""
    "(or (= (fake_mul x y) (* 2.0 y)) (not (<= x 2.0)) (not (>= x 2.0)))";
  check false (US.Unverified "th-lemma") header
    (String.concat "" (List.init 28 (fun _ -> "(assert true)"))) clause

let sorted_real_constant_products () =
  let check = check_sorted_product_clause in
  let header = "(declare-const x Real)(declare-const y Real)(declare-const z Real)" in
  let fixed k = "(assert (<= x " ^ k ^ "))(assert (>= x " ^ k ^ "))" in
  List.iter (fun k ->
    check true (US.Unverified "arith/lp-monomial-interval") header (fixed k)
      ("(<= (* x y) (* " ^ k ^ " y))");
    check true (US.Unverified "arith/lp-monomial-interval") header (fixed k)
      ("(>= (* y x) (* " ^ k ^ " y))"))
    ["0.0"; "1.0"; "2.0"; "(- 1.0)"];
  let conflict = fixed "2.0" ^ "(assert (> (* x y) (* 2.0 y)))" in
  check true (US.Unverified "th-lemma") header conflict "false";
  check false (US.ArithmeticFarkas []) header conflict "false";
  let clause = "(or (not (= x 2.0)) (<= (* x y) (* 2.0 y)))" in
  check true (US.Unverified "assumed:nlsat") header "" clause;
  check true (US.ArithmeticFarkas []) header "" clause;
  check false US.LemmaRule header "" clause;
  check false (US.Unverified "arith/lp-monomial-interval") header
    "(assert (<= x 2.0))" "(<= (* x y) (* 2.0 y))";
  check false (US.Unverified "arith/lp-monomial-interval") header
    "(assert (>= x 2.0))" "(<= (* x y) (* 2.0 y))";
  check false (US.Unverified "arith/lp-monomial-interval") header (fixed "2.0") "(<= (* x y) (* 3.0 y))";
  check false (US.Unverified "arith/lp-monomial-interval") header (fixed "2.0") "(<= (* z y) (* 2.0 y))";
  check false (US.Unverified "assumed:nlsat")
    (header ^ "(declare-fun fake_mul (Real Real) Real)") (fixed "2.0") "(<= (fake_mul x y) (* 2.0 y))"

let sorted_real_product_equalities () =
  let check = check_sorted_product_clause ~int_kernel_refuses:true ~equality_judgment:true in
  let rule = US.Unverified "arith/lp-monomial-substitute" in
  let header = "(declare-const x Real)(declare-const y Real)(declare-const z Real)" in
  let fixed k = "(assert (<= x " ^ k ^ "))(assert (>= x " ^ k ^ "))" in
  List.iter (fun k ->
    check true rule header (fixed k) ("(= (* x y) (* " ^ k ^ " y))");
    check true rule header (fixed k) ("(= (* " ^ k ^ " y) (* y x))"))
    ["0.0"; "1.0"; "2.0"; "(- 1.0)"];
  check true (US.Unverified "th-lemma") header (fixed "2.0") "(= (* x y) (* 2.0 y))";
  check true (US.ArithmeticFarkas []) header (fixed "2.0") "(= (* x y) (* 2.0 y))";
  check false US.LemmaRule header (fixed "2.0") "(= (* x y) (* 2.0 y))";
  check false rule header "(assert (>= x 2.0))" "(= (* x y) (* 2.0 y))";
  check false rule header "(assert (<= x 2.0))" "(= (* x y) (* 2.0 y))";
  check false rule header (fixed "2.0") "(= (* x y) (* 3.0 y))";
  check false rule header (fixed "2.0") "(= (* z y) (* 2.0 y))";
  check false rule header "(assert (>= x 0.0))(assert (>= y 0.0))" "(= (* x y) 0.0)";
  check false rule header "(assert (<= x 0.0))(assert (>= y 0.0))" "(= (* x y) 0.0)";
  check false rule (header ^ "(declare-fun fake_mul (Real Real) Real)") (fixed "2.0")
    "(= (fake_mul x y) (* 2.0 y))";
  check true rule header
    (fixed "2.0" ^ "(assert (<= (* x y) 1.0))(assert (>= (* x y) 1.0))") "(= 0.5 y)";
  check true rule header
    (fixed "2.0" ^ "(assert (<= (* x (/ z x)) 1.0))(assert (>= (* x (/ z x)) 1.0))")
    "(= (/ z x) 0.5)"

let sorted_real_product_clauses () =
  let check = check_sorted_product_clause in
  let header = "(declare-const x Real)(declare-const y Real)(declare-const z Real)" in
  let positive = "(or (<= x 0.0) (<= y 0.0) (> (* x y) 0.0))" in
  check true (US.Unverified "th-lemma") header "" positive;
  check true (US.Unverified "assumed:nlsat") header "" positive;
  check false US.LemmaRule header "" positive;
  check false (US.Unverified "assumed:nlsat") header ""
    "(or (< x 0.0) (<= y 0.0) (> (* x y) 0.0))";
  check false (US.ArithmeticFarkas []) header ""
    "(or (<= x 0.0) (<= y 0.0) (> (* x z) 0.0))";
  check true (US.Unverified "unrecognized-product") header ""
    "(or (< x 0.0) (> y 0.0) (<= (* x y) 0.0))";
  check true (US.Unverified "unrecognized-product") header ""
    "(or (> x 0.0) (< y 0.0) (<= (* y x) 0.0))";
  check true (US.Unverified "arith/lp-monomial-interval") header
    "(assert (<= y 0.0))(assert (>= x 2.0))(assert (<= x 2.0))"
    "(<= (* 1.0 (* x y)) 0.0)";
  check false (US.Unverified "arith/lp-monomial-interval") header
    "(assert (>= x 2.0))(assert (<= x 2.0))" "(<= (* 1.0 (* x y)) 0.0)";
  check false (US.Unverified "assumed:nlsat")
    (header ^ "(declare-fun fake_mul (Real Real) Real)") ""
    "(or (<= x 0.0) (<= y 0.0) (> (fake_mul x y) 0.0))"

let sorted_integer_nonnegative_products () =
  let module K = Z3_Proof_Checker in
  let module R = Z3_Proof_Clause in
  let check expected rule source =
    let c = context () in
    let native = parse c (source ^ "(assert false)") in
    let st = B.marshal_expressions (B.empty_state ()) native in
    let schema = N.view_datatypes st.B.retained_sorts in
    let facts = List.filter (fun e -> e <> R.false_expr) (List.map (B.cached_expression st) native) in
    let entries = List.map (fun formula -> { PS.rule = US.Asserted; formula; premise_ids = [] }) facts in
    let root = { PS.rule = rule; formula = R.false_expr;
                 premise_ids = List.mapi (fun i _ -> Z.of_int i) facts } in
    let doc = { PS.declarations = st.B.all_declarations; expressions = st.B.all_expressions;
                assertions = facts; entries = entries @ [root]; root = Z.of_int (List.length facts) } in
    require (K.check_document_epsilon schema doc = Some (if expected then Z.zero else Z.one))
      "unexpected integer nonnegative-product document verdict";
    if expected then (
      require (K.check_document_epsilon schema { doc with PS.assertions = [] } = None)
        "integer product checking accepted missing assertions";
      let premise formula = { US.conclusion = US.Holds formula; hypotheses = [List.hd facts] } in
      let node = { US.kind = rule; conclusion = US.Holds R.false_expr; premises = List.map premise facts } in
      match K.check_node schema [] node with
      | Some (fact, n) ->
        require (Z.equal n Z.zero && fact.US.hypotheses = [List.hd facts])
          "integer product checking dropped an inherited hypothesis"
      | None -> failwith "integer product node rejected")
  in
  let header = "(declare-const x Int)(declare-const y Int)(declare-const c Int)" in
  let good = header ^
    "(assert (>= x 0))(assert (>= y 0))(assert (< c 0))\
     (assert (<= (+ (* x y) (* (- 1) c)) 0))" in
  check true (US.Unverified "th-lemma") good;
  check true (US.Unverified "th-lemma") (header ^
    "(assert (>= x 0))(assert (>= y 0))(assert (< c 0))\
     (assert (<= (+ (* y x) (* (- 1) c)) 0))");
  check true (US.Unverified "th-lemma") (header ^
    "(assert (= x 0))(assert (>= y 0))(assert (< c 0))(assert (<= (* x y) c))");
  check false (US.Unverified "th-lemma") (header ^
    "(assert (>= x 0))(assert (<= y 0))(assert (< c 0))(assert (<= (* x y) c))");
  check false (US.Unverified "th-lemma") (header ^
    "(assert (>= x 0))(assert (< c 0))(assert (<= (* x y) c))");
  check false (US.Unverified "th-lemma") (header ^
    "(assert (>= x 0))(assert (>= y 0))(assert (< c 0))(assert (<= (* x c) c))");
  check false (US.ArithmeticFarkas []) good;
  let strict = header ^
    "(assert (> x 0))(assert (> y 0))(assert (<= c 0))\
     (assert (<= (+ (* x y) (* (- 1) c)) 0))" in
  check true (US.Unverified "th-lemma") strict;
  check true (US.Unverified "th-lemma") (header ^
    "(assert (>= x 1))(assert (>= y 1))(assert (<= c 0))(assert (<= (* y x) c))");
  check false (US.Unverified "th-lemma") (header ^
    "(assert (>= x 1))(assert (>= y 0))(assert (<= c 0))(assert (<= (* x y) c))");
  check false (US.Unverified "th-lemma") (header ^
    "(assert (= x 0))(assert (>= y 1))(assert (<= c 0))(assert (<= (* x y) c))");
  check false (US.ArithmeticFarkas []) strict;
  let opposite = header ^
    "(assert (>= x 0))(assert (<= y 0))(assert (> c 0))\
     (assert (>= (+ (* x y) (* (- 1) c)) 0))" in
  check true (US.Unverified "th-lemma") opposite;
  check true (US.Unverified "th-lemma") (header ^
    "(assert (<= x 0))(assert (>= y 0))(assert (> c 0))(assert (>= (* x y) c))");
  check true (US.Unverified "th-lemma") (header ^
    "(assert (<= x 0))(assert (<= y 0))(assert (< c 0))(assert (<= (* x y) c))");
  check true (US.Unverified "th-lemma") (header ^
    "(assert (= x 0))(assert (>= y 0))(assert (> c 0))(assert (>= (* x y) c))");
  check false (US.Unverified "th-lemma") (header ^
    "(assert (>= x 0))(assert (>= y 0))(assert (> c 0))(assert (>= (* x y) c))");
  check false (US.Unverified "th-lemma") (header ^
    "(assert (<= x 0))(assert (>= y 0))(assert (< c 0))(assert (<= (* x y) c))");
  check false (US.Unverified "th-lemma") (header ^
    "(assert (= x 0))(assert (<= y 0))(assert (>= c 0))(assert (>= (* x y) c))");
  check false (US.ArithmeticFarkas []) opposite;
  let strict_opposite = header ^
    "(assert (> x 0))(assert (< y 0))(assert (>= c 0))\
     (assert (>= (+ (* x y) (* (- 1) c)) 0))" in
  check true (US.Unverified "th-lemma") strict_opposite;
  check true (US.Unverified "th-lemma") (header ^
    "(assert (<= x (- 1)))(assert (>= y 1))(assert (>= c 0))(assert (>= (* x y) c))");
  check true (US.Unverified "th-lemma") (header ^
    "(assert (< x 0))(assert (< y 0))(assert (<= c 0))(assert (<= (* x y) c))");
  check false (US.Unverified "th-lemma") (header ^
    "(assert (>= x 1))(assert (<= y 0))(assert (>= c 0))(assert (>= (* x y) c))");
  check false (US.Unverified "th-lemma") (header ^
    "(assert (= x 0))(assert (<= y (- 1)))(assert (>= c 0))(assert (>= (* x y) c))");
  check false (US.Unverified "th-lemma") (header ^
    "(assert (<= x (- 1)))(assert (<= y 0))(assert (<= c 0))(assert (<= (* x y) c))");
  check false (US.ArithmeticFarkas []) strict_opposite

let sorted_real_linear_equalities () =
  let module K = Z3_Proof_Checker in
  let c = context () in
  let native = parse c
    "(declare-const x Real)(declare-const y Real)\
     (assert (>= x 1))(assert (<= x 1))(assert (>= y 0))(assert (<= y 0))\
     (assert (= 1 (+ x y)))(assert (not (= 1 (+ x y))))(assert false)" in
  let st = B.marshal_expressions (B.empty_state ()) native in
  let schema = N.view_datatypes st.B.retained_sorts in
  let facts, equation, negative, falsity = match List.map (B.cached_expression st) native with
    | [a; b; c; d; equation; negative; falsity] -> [a; b; c; d], equation, negative, falsity
    | _ -> failwith "expected Real equality reconstruction formulas" in
  let check expected rule facts =
    let assertions = facts @ [negative] in
    let goal_id = List.length assertions in
    let entries = List.map (fun formula ->
        { PS.rule = US.Asserted; formula; premise_ids = [] }) assertions in
    let goal = { PS.rule = rule; formula = equation;
                 premise_ids = List.mapi (fun i _ -> Z.of_int i) facts } in
    let root = { PS.rule = US.UnitResolution; formula = falsity;
                 premise_ids = [Z.of_int goal_id; Z.of_int (goal_id - 1)] } in
    let doc = { PS.declarations = st.B.all_declarations; expressions = st.B.all_expressions;
                assertions; entries = entries @ [goal; root]; root = Z.of_int (goal_id + 1) } in
    require (K.check_document_epsilon schema doc = Some (if expected then Z.zero else Z.one))
      "unexpected Real equality reconstruction document verdict";
    if expected then (
      require (K.check_document_epsilon schema { doc with PS.assertions = [] } = None)
        "Real equality reconstruction accepted missing assertions";
      let premise formula = { US.conclusion = US.Holds formula; hypotheses = [List.hd facts] } in
      let node = { US.kind = rule; conclusion = Option.get (US.classify_fact equation);
                   premises = List.map premise facts } in
      match K.check_node schema [] node with
      | Some (fact, pending) ->
        require (Z.equal pending Z.zero && fact.US.hypotheses = [List.hd facts])
          "Real equality reconstruction dropped an inherited hypothesis"
      | None -> failwith "Real equality reconstruction rejected a valid node")
  in
  check true (US.Unverified "th-lemma") facts;
  check true US.RewriteRule facts;
  check false (US.Unverified "th-lemma") (List.tl facts);
  check false (US.ArithmeticFarkas []) facts;
  let left, right = match Option.get (US.classify_fact equation) with
    | US.Equal (a, b) -> a, b | _ -> failwith "expected a numeric equality" in
  require (not (Z3_Arith_Real_Linear.implied_equality schema
                  (List.init 31 (fun i -> List.nth facts (i mod 4))) left right))
    "Real equality reconstruction ignored its literal budget"

let sorted_real_product_signs () =
  let module K = Z3_Proof_Checker in
  let module RP = Z3_Arith_Real_Product in
  let module R = Z3_Proof_Clause in
  let check expected source =
    let c = context () in
    let native = parse c (source ^ "(assert false)") in
    let st = B.marshal_expressions (B.empty_state ()) native in
    let schema = N.view_datatypes st.B.retained_sorts in
    let formulas = List.map (B.cached_expression st) native in
    let facts = List.filter (fun e -> e <> R.false_expr) formulas in
    let entries = List.map (fun formula ->
        { PS.rule = US.Asserted; formula; premise_ids = [] }) facts in
    let final = { PS.rule = US.Unverified "th-lemma"; formula = R.false_expr;
                  premise_ids = List.mapi (fun i _ -> Z.of_int i) facts } in
    let doc = { PS.declarations = st.B.all_declarations; expressions = st.B.all_expressions;
                assertions = facts; entries = entries @ [final]; root = Z.of_int (List.length facts) } in
    require (RP.check schema facts = expected) "unexpected Real product-sign verdict";
    require (K.check_document_epsilon schema doc = Some (if expected then Z.zero else Z.one))
      "Real positive-product document did not preserve its pending count";
    if expected then (
      require (K.check_document_epsilon schema { doc with PS.assertions = [] } = None)
        "Real positive-product document accepted missing assertions";
      let premise formula = { US.conclusion = US.Holds formula; hypotheses = [List.hd facts] } in
      let node = { US.kind = final.PS.rule; conclusion = US.Holds R.false_expr;
                   premises = List.map premise facts } in
      match K.check_node schema [] node with
      | Some (fact, pending) ->
        require (Z.equal pending Z.zero && fact.US.hypotheses = [List.hd facts])
          "Real positive-product checking dropped a premise hypothesis"
      | None -> failwith "Real positive-product node was rejected")
  in
  let declarations = "(declare-const x Real)(declare-const y Real)(declare-const c Real)" in
  check true (declarations ^
    "(assert (> x 0))(assert (> y 0))(assert (<= (* x y) 0))");
  check true (declarations ^
    "(assert (>= c 0))(assert (not (>= (+ c (* (- 1) x)) 0)))\
     (assert (not (<= y 0)))(assert (<= (* x y) 0))");
  check false (declarations ^
    "(assert (>= x 0))(assert (> y 0))(assert (<= (* x y) 0))");
  check false (declarations ^
    "(assert (> x 0))(assert (>= y 0))(assert (<= (* x y) 0))");
  check false (declarations ^
    "(assert (> x 0))(assert (> y 0))(assert (<= (* x c) 0))");
  check true (declarations ^
    "(assert (>= x 0))(assert (<= y 0))(assert (> c 0))\
     (assert (<= (+ c (* (- 1) (* x y))) 0))");
  check true (declarations ^
    "(assert (>= x 0))(assert (<= y 0))(assert (> c 0))\
     (assert (<= (+ c (* (- 1) (* y x))) 0))");
  check true (declarations ^
    "(assert (= x 0))(assert (<= y 0))(assert (> c 0))(assert (<= c (* x y)))");
  check false (declarations ^
    "(assert (>= x 0))(assert (>= y 0))(assert (> c 0))(assert (<= c (* x y)))");
  check false (declarations ^
    "(assert (>= x 0))(assert (<= y 0))(assert (<= c 0))(assert (<= c (* x y)))");
  check false (declarations ^
    "(assert (>= x 0))(assert (<= y 0))(assert (> c 0))(assert (<= c (* x c)))");
  check false (declarations ^ "(declare-fun fake_mul (Real Real) Real)" ^
    "(assert (>= x 0))(assert (<= y 0))(assert (> c 0))(assert (<= c (fake_mul x y)))")

(* Real equality/order clauses (Z3_Proof_Checker.real_order, the Real mirror of the Int order_clause)
   on the Sorted route. z3's arith_eq_adapter lemmas over Real terms (`not (x = y) \/ x <= y`, the
   three-literal `(x = y) \/ not (x <= y) \/ not (y <= x)` and their difference forms) are certified
   on the Sorted route (check_document_epsilon), each clause node is checked by real_order and by
   no other kernel (the old consequence refuses it). On the marshalled producer node itself, a strict
   comparison, a wrong target, a twin operand, a counterfeit `=` or `<=`, a positive equation and a
   fourth literal stay pending, and a schema registering a datatype named Real closes the gate.
   The clause is admitted by the depth walk of Z3_Quantifier_NnfReplay.shallow (4,096 levels) before any
   comparison, on the normal stack: with unshared equal deep operands f^n(a) the deepest node of
   the clause is at depth n + 3, so n = 4,093 is checked and n = 4,094 refused, a mismatch at the
   bottom of f^4093 is refused after the comparison, and 200,000 levels are refused by the walk. *)
let sorted_real_order_clauses () =
  let module K = Z3_Proof_Checker in
  let real_sort = A.SortApp (A.RealSymbol, []) in
  let header = "(declare-fun f (Real) Real)(declare-fun g (Real) Real)(declare-const a Real)(declare-const b Real)" in
  let clause_step e = match US.classify_fact e.PS.formula with
    | Some (US.Holds clause) when e.PS.rule = US.Unverified "th-lemma" && K.real_order_clause clause -> Some clause
    | _ -> None in
  let node clause = { US.kind = US.Unverified "th-lemma"; conclusion = US.Holds clause; premises = [] } in
  let pending schema clause = match K.check_node schema [] (node clause) with
    | Some (_, pending) -> pending
    | None -> failwith "a well-sorted Real clause node was rejected" in
  let certified name source =
    let assertions, proof = unsat source in
    let doc, schema = B.marshal_with_datatypes assertions proof in
    let steps = List.filter_map clause_step doc.PS.entries in
    require (steps <> []) (name ^ ": no Real order clause step was produced");
    require (K.check_document_epsilon schema doc = Some Z.zero) (name ^ ": the Real order refutation was not certified");
    steps, schema in
  let triangle, schema = certified "triangle" (header ^ "(assert (= (f a) 2.0))(assert (> (f a) 3.0))") in
  let pair, _ = certified "pair"
      (header ^ "(assert (= (f a) (g b)))(assert (< (f a) (+ (g b) 1.0)))(assert (> (f a) (+ (g b) 2.0)))") in
  let bounds, _ = certified "bounds"
      (header ^ "(assert (<= (f a) (g b)))(assert (>= (f a) (g b)))(assert (not (= (f a) (g b))))") in
  List.iter (fun clause ->
      require (K.real_order schema (node clause) && Z.equal (pending schema clause) Z.zero &&
               not (K.consequence schema [] clause))
        "a producer Real clause was not checked by real_order alone")
    (triangle @ pair @ bounds);
  let disj, negation, eq_decl, x, y, le_decl, x', y' = match List.hd triangle with
    | A.App (disj, [A.App (negation, [A.App (eq_decl, [x; y])]); A.App (le_decl, [x'; y'])]) ->
        disj, negation, eq_decl, x, y, le_decl, x', y'
    | _ -> failwith "expected (or (not (= x y)) (<= x y))" in
  let equation = A.App (eq_decl, [x; y]) in
  let negated = A.App (negation, [equation]) in
  let le_of a b = A.App (le_decl, [a; b]) in
  let real_constant name params = A.App ({ A.decl_name = name; domain = []; range = real_sort; interp = None;
                                           int_params = params }, []) in
  let twin = match x with
    | A.App (k, args) -> A.App ({ k with A.int_params = [Z.of_int 7] }, args)
    | _ -> failwith "expected an application x" in
  let or_of args = A.App (disj, args) in
  let mutants = [
    or_of [negated; A.App ({ le_decl with A.decl_name = "<"; interp = Some Z3_Ast_Tags.op_arith_lt }, [x'; y'])], "strict";
    or_of [negated; A.App ({ le_decl with A.decl_name = ">"; interp = Some Z3_Ast_Tags.op_arith_gt }, [x'; y'])], "greater";
    or_of [negated; le_of x' (real_constant "z" [])], "wrong target";
    or_of [negated; le_of twin y'], "twin operand";
    or_of [A.App (negation, [A.App ({ eq_decl with A.interp = None }, [x; y])]); le_of x' y'], "counterfeit =";
    or_of [negated; A.App ({ le_decl with A.interp = None }, [x'; y'])], "counterfeit <=";
    or_of [equation; le_of x' y'], "positive equation";
    or_of [A.App (negation, [negated]); le_of x' y'], "doubled negation";
    A.App ({ disj with A.domain = [A.bool_sort; A.bool_sort; A.bool_sort; A.bool_sort] },
           [negated; le_of x' y'; le_of y' x'; le_of x' y']), "four literals"] in
  List.iter (fun (clause, name) ->
      require (not (K.real_order schema (node clause)) && Z.gt (pending schema clause) Z.zero)
        ("a Real clause mutant was checked: " ^ name))
    mutants;
  let real_box = { A.decl_name = "real-box"; domain = []; range = real_sort;
                   interp = Some Z3_Datatype_Syntax.op_constructor; int_params = [Z.zero; Z.zero; Z.zero] } in
  let is_real_box = { A.decl_name = "is-real-box"; domain = [real_sort]; range = A.bool_sort;
                      interp = Some Z3_Datatype_Syntax.op_recognizer; int_params = [Z.zero; Z.zero] } in
  let real_datatype = { Z3_Datatype_Signature.sorts = [real_sort];
                        cases = [{ Z3_Datatype_Signature.constructor = real_box; recognizer = is_real_box;
                                   accessors = [] }] } in
  require (Z3_Datatype_Signature.valid real_datatype && not (Z3_Arith_Real_Semantics.real_primitive real_datatype))
    "the Real datatype schema does not close the Real gate";
  require (not (K.real_order real_datatype (node (List.hd triangle))) &&
           Z.gt (pending real_datatype (List.hd triangle)) Z.zero)
    "a Real clause was checked on a schema registering a datatype named Real";
  let f_decl = { A.decl_name = "f"; domain = [real_sort]; range = real_sort; interp = None; int_params = [] } in
  let rec chain n acc = if n = 0 then acc else chain (n - 1) (A.App (f_decl, [acc])) in
  let deep n bottom other =
    or_of [A.App (negation, [A.App (eq_decl, [chain n bottom; chain n bottom])]);
           A.App (le_decl, [chain n bottom; chain n other])] in
  let a_const = real_constant "a" [] and b_const = real_constant "b" [] in
  let exact = deep 4093 a_const a_const in
  require (K.real_order_clause exact && K.real_order schema (node exact) && Z.equal (pending schema exact) Z.zero)
    "a 4,093-deep Real clause was not checked";
  let one_over = deep 4094 a_const a_const in
  require (not (K.real_order_clause one_over) && not (K.real_order schema (node one_over)))
    "a 4,094-deep Real clause was admitted";
  let differing = deep 4093 a_const b_const in
  require (not (K.real_order schema (node differing)) && Z.gt (pending schema differing) Z.zero)
    "a 4,093-deep Real clause with different operands was checked";
  let huge = deep 200_000 a_const a_const in
  require (not (K.real_order_clause huge) && not (K.real_order schema (node huge)))
    "a 200,000-deep Real clause was admitted"

(* Guarded Int div/mod clauses (Z3_Proof_Checker.division_clause, the Sorted Int division laws of
   Z3_Arith_Integer_DivisionSoundness): the producer's premise-free th-lemma clauses of z3's div/mod axioms
   (d = 0 \/ mod x d >= 0, d <= 0 \/ (mod x d) + (-1)*d <= -1, d >= 0 \/ (mod x d) + d <= -1 and
   d = 0 \/ x = d*(div x d) + mod x d) are certified on the Sorted route (check_document_epsilon) and each
   clause node is checked by Z3_Proof_Checker.division_order alone. On the producer's own clause a
   lookalike mod (no kind tag, the div tag, a twin parameter, another name), a counterfeit `=`, a
   missing guard, a wrong guard constant and bound constant and a third literal are refused; the clause
   must be shallow before any comparison (n = 4,093 accepted, 4,094 and 200,000 refused). *)
let sorted_int_division_clauses () =
  let module K = Z3_Proof_Checker in
  let int_sort = A.SortApp (A.IntSymbol, []) in
  let clause_step e = match US.classify_fact e.PS.formula with
    | Some (US.Holds clause) when e.PS.rule = US.Unverified "th-lemma" && K.division_clause clause -> Some clause
    | _ -> None in
  let node clause = { US.kind = US.Unverified "th-lemma"; conclusion = US.Holds clause; premises = [] } in
  let pending schema clause = match K.check_node schema [] (node clause) with
    | Some (_, pending) -> pending
    | None -> failwith "a well-sorted Int clause node was rejected" in
  let certified name source =
    let assertions, proof = unsat source in
    let doc, schema = B.marshal_with_datatypes assertions proof in
    let steps = List.filter_map clause_step doc.PS.entries in
    require (steps <> []) (name ^ ": no guarded division clause step was produced");
    require (K.check_document_epsilon schema doc = Some Z.zero) (name ^ ": the division refutation was not certified");
    steps, schema in
  let header = "(declare-const x Int)(declare-const d Int)" in
  let lower, schema = certified "lower" (header ^ "(assert (not (= d 0)))(assert (< (mod x d) 0))") in
  let upper_positive, _ = certified "upper-positive" (header ^ "(assert (> d 0))(assert (>= (mod x d) d))") in
  let upper_negative, _ = certified "upper-negative" (header ^ "(assert (< d 0))(assert (> (+ (mod x d) d) (- 1)))") in
  let decomposition, _ = certified "decomposition"
      (header ^ "(assert (not (= d 0)))(assert (not (= x (+ (* d (div x d)) (mod x d)))))") in
  List.iter (fun clause ->
      require (K.division_order (node clause) && Z.equal (pending schema clause) Z.zero &&
               not (K.consequence schema [] clause))
        "a producer division clause was not checked by division_order alone")
    (lower @ upper_positive @ upper_negative @ decomposition);
  let rec find_literal pred = function
    | [] -> failwith "the expected producer clause shape was not found"
    | clause :: rest -> (match pred clause with Some shape -> shape | None -> find_literal pred rest) in
  (* d = 0 \/ mod x d >= 0 *)
  let disj, eq_decl, d, zero_numeral, ge_decl, mod_decl, x', d', zero' =
    find_literal (function
        | A.App (disj, [A.App (eq_decl, [d; zero]); A.App (ge_decl, [A.App (mod_decl, [x'; d']); zero'])])
          when mod_decl.A.decl_name = "mod" ->
            Some (disj, eq_decl, d, zero, ge_decl, mod_decl, x', d', zero')
        | _ -> None)
      lower in
  let or_of args = A.App (disj, args) in
  let guard = A.App (eq_decl, [d; zero_numeral]) in
  let body = A.App (ge_decl, [A.App (mod_decl, [x'; d']); zero']) in
  let with_mod decl = A.App (ge_decl, [A.App (decl, [x'; d']); zero']) in
  let numeral n = match zero_numeral with
    | A.App (k, args) -> A.App ({ k with A.int_params = [Z.of_int n; Z.one] }, args)
    | _ -> failwith "expected a numeral" in
  (* the numeral instance x = 7, d = -2 (7 div -2 = -3, 7 mod -2 = 1) of the lower bound and of the
     decomposition is checked (the decomposition's declarations come from the producer's own clause), and the
     zero-divisor controls at numerals are refused: a unit clause (no guard) and a guard on the dividend *)
  let seven = numeral 7 and minus_two = numeral (-2) and zero_n = numeral 0 in
  let remainder a b = A.App (mod_decl, [a; b]) in
  let instance_lower = or_of [A.App (eq_decl, [minus_two; zero_n]); A.App (ge_decl, [remainder seven minus_two; zero_n])] in
  require (K.division_order (node instance_lower) && Z.equal (pending schema instance_lower) Z.zero &&
           not (K.consequence schema [] instance_lower))
    "the numeral instance 7 mod -2 >= 0 was not checked by division_order alone";
  (* a numeral divisor: the guard 3 = 0 is false and mod x 3 >= 0 is valid, a POSITIVE control accepted by the new
     validator itself (division_order called directly, so no older fallback masks it) *)
  let numeral_divisor = or_of [A.App (eq_decl, [numeral 3; zero_n]); A.App (ge_decl, [remainder x' (numeral 3); zero_n])] in
  require (K.division_order (node numeral_divisor) && Z.equal (pending schema numeral_divisor) Z.zero &&
           not (K.consequence schema [] numeral_divisor))
    "the numeral divisor clause d = 3 was not checked by division_order alone";
  let instance_decomposition = match find_literal (function
      | A.App (_, [_; A.App (eq3, [_; A.App (plus_decl, [A.App (times_decl, [_; A.App (div_decl, [_; _])]); _])])])
      | A.App (_, [_; A.App (eq3, [A.App (plus_decl, [A.App (times_decl, [_; A.App (div_decl, [_; _])]); _]); _])])
        -> Some (eq3, plus_decl, times_decl, div_decl)
      | _ -> None) decomposition with
    | eq3, plus_decl, times_decl, div_decl ->
        let quotient = A.App (div_decl, [seven; minus_two]) in
        or_of [A.App (eq_decl, [minus_two; zero_n]);
               A.App (eq3, [seven; A.App (plus_decl, [A.App (times_decl, [minus_two; quotient]); remainder seven minus_two])])] in
  require (K.division_order (node instance_decomposition) && Z.equal (pending schema instance_decomposition) Z.zero)
    "the numeral instance 7 = -2 * (7 div -2) + 7 mod -2 was not checked";
  let zero_divisor_controls = [
    A.App (ge_decl, [remainder seven zero_n; zero_n]), "mod 7 0 >= 0 without a guard";
    or_of [A.App (eq_decl, [seven; zero_n]); A.App (ge_decl, [remainder seven zero_n; zero_n])], "a guard on the dividend"] in
  List.iter (fun (clause, name) ->
      require (not (K.division_order (node clause)) && Z.gt (pending schema clause) Z.zero)
        ("a zero-divisor control was checked: " ^ name))
    zero_divisor_controls;
  let mutants = [
    or_of [guard; with_mod { mod_decl with A.interp = None }], "counterfeit mod";
    or_of [guard; with_mod { mod_decl with A.interp = Some Z3_Arith_Integer_Division.op_idiv }], "mod with the div tag";
    or_of [guard; with_mod { mod_decl with A.int_params = [Z.of_int 1] }], "twin mod";
    or_of [guard; with_mod { mod_decl with A.decl_name = "remainder" }], "renamed mod";
    or_of [A.App ({ eq_decl with A.interp = None }, [d; zero_numeral]); body], "counterfeit =";
    or_of [A.App (eq_decl, [d; numeral 1]); body], "wrong guard constant";
    or_of [guard; A.App (ge_decl, [A.App (mod_decl, [x'; d']); numeral 1])], "wrong bound constant";
    or_of [A.App (eq_decl, [x'; zero_numeral]); body], "guard on x";
    body, "missing guard";
    A.App ({ disj with A.domain = [A.bool_sort; A.bool_sort; A.bool_sort] }, [guard; body; guard]), "three literals"] in
  List.iter (fun (clause, name) ->
      require (not (K.division_order (node clause)) && Z.gt (pending schema clause) Z.zero)
        ("a division clause mutant was checked: " ^ name))
    mutants;
  let f_decl = { A.decl_name = "f"; domain = [int_sort]; range = int_sort; interp = None; int_params = [] } in
  let rec chain n acc = if n = 0 then acc else chain (n - 1) (A.App (f_decl, [acc])) in
  let deep n bottom other =
    or_of [A.App (eq_decl, [chain n bottom; zero_numeral]);
           A.App (ge_decl, [A.App (mod_decl, [chain n bottom; chain n other]); zero_numeral])] in
  let constant name = A.App ({ A.decl_name = name; domain = []; range = int_sort; interp = None; int_params = [] }, []) in
  let a_const = constant "a" and b_const = constant "b" in
  let exact = deep 4093 a_const a_const in
  require (K.division_clause exact && K.division_order (node exact) && Z.equal (pending schema exact) Z.zero)
    "a 4,093-deep division clause was not checked";
  let one_over = deep 4094 a_const a_const in
  require (not (K.division_clause one_over) && not (K.division_order (node one_over)))
    "a 4,094-deep division clause was admitted";
  let differing = deep 4093 a_const b_const in
  require (not (K.division_order (node differing)) && Z.gt (pending schema differing) Z.zero)
    "a 4,093-deep division clause with different operands was checked";
  let huge = deep 200_000 a_const a_const in
  require (not (K.division_clause huge) && not (K.division_order (node huge)))
    "a 200,000-deep division clause was admitted"

(* Real equation rewrites (Z3_Arith_Real_Linear.real_equivalent): the producer's premise-free closed
   `rewrite` steps that renormalize a Real equation (x = y becomes x + (-1)*y = 0, coefficients on the
   other side) or decide an equation of constants ((= 2 0) is false) are certified on the Sorted route
   (check_document_epsilon) and each equation node is checked by Z3_Proof_Checker.real_rewrite. On parsed
   native expressions the same, opposite and proportional difference forms and the constant equations
   are accepted; a wrong sign, offset or target and a wrong constant are refused. Int equations are
   outside the Real-only decision but can use the arithmetic fallback. A
   quant-intro leaf with a Real equation under two binders replays with the Real gate and stays
   pending without it. *)
let sorted_real_equation_rewrites () =
  let module K = Z3_Proof_Checker in
  let module LIN = Z3_Arith_Real_Linear in
  let module NR = Z3_Quantifier_NnfReplay in
  let equation_step e = match US.classify_fact e.PS.formula with
    | Some (US.Equal (l, r)) when e.PS.rule = US.RewriteRule &&
        (LIN.real_equation_equivalent l r || LIN.real_constant_equation l r || LIN.real_constant_equation r l) ->
        Some (l, r)
    | _ -> None in
  let node l r = { US.kind = US.RewriteRule; conclusion = US.Equal (l, r); premises = [] } in
  let pending schema l r = match K.check_node schema [] (node l r) with
    | Some (_, pending) -> pending
    | None -> failwith "a well-sorted Real equation rewrite was rejected" in
  let certified name source =
    let assertions, proof = unsat source in
    let doc, schema = B.marshal_with_datatypes assertions proof in
    let steps = List.filter_map equation_step doc.PS.entries in
    require (steps <> []) (name ^ ": no Real equation rewrite step was produced");
    require (K.check_document_epsilon schema doc = Some Z.zero) (name ^ ": the refutation was not certified");
    List.iter (fun (l, r) ->
        require (K.real_rewrite schema (node l r) && Z.equal (pending schema l r) Z.zero)
          (name ^ ": a producer equation rewrite node was not checked"))
      steps;
    steps, doc in
  ignore (certified "renormalized"
            "(declare-fun f (Real) Real)(declare-const x Real)\
             (assert (= (f (* 2.0 x)) (* 2.0 x)))(assert (not (= (+ (f (* 2.0 x)) (* (- 2.0) x)) 0.0)))");
  ignore (certified "constant" "(declare-const p Bool)(assert (or p (= 2.0 0.0)))(assert (not p))");
  let c = context () in
  let native = parse c
    "(declare-const x Real)(declare-const y Real)(declare-const z Real)(declare-const n Int)(declare-const m Int)\
     (assert (= x y))(assert (= y x))(assert (= (+ x (* (- 1.0) y)) 0.0))(assert (= (* 3.0 x) (* 3.0 y)))\
     (assert (= (+ x y) 0.0))(assert (= (+ x (* (- 1.0) y)) 1.0))(assert (= (+ x (* (- 1.0) z)) 0.0))\
     (assert (= 2.0 0.0))(assert (= 2.0 2.0))(assert (= (/ 1.0 2.0) (/ 2.0 4.0)))(assert false)(assert true)\
     (assert (= n m))(assert (= (+ n (* (- 1) m)) 0))" in
  let st = B.marshal_expressions (B.empty_state ()) native in
  let schema = N.view_datatypes st.B.retained_sorts in
  let eq_xy, eq_yx, diff_zero, scaled, sum_zero, diff_one, target_zero, two_zero, two_two, halves, falsity, truth,
      int_eq, int_diff = match List.map (B.cached_expression st) native with
    | [a; b; c; d; e; f; g; h; i; j; k; l; m; n] -> a, b, c, d, e, f, g, h, i, j, k, l, m, n
    | _ -> failwith "expected the Real equation regression formulas" in
  List.iter (fun (l, r, name) ->
      require (K.real_rewrite schema (node l r) && Z.equal (pending schema l r) Z.zero)
        ("a Real equation rewrite was not checked: " ^ name))
    [eq_xy, diff_zero, "renormalized";
     diff_zero, eq_xy, "renormalized, reversed sides";
     eq_xy, eq_yx, "commuted";
     eq_xy, scaled, "proportional";
     two_zero, falsity, "constant false";
     two_two, truth, "constant true";
     halves, truth, "rational constants"];
  List.iter (fun (l, r, name) ->
      require (not (K.real_rewrite schema (node l r)) && Z.gt (pending schema l r) Z.zero)
        ("a Real equation rewrite mutant was checked: " ^ name))
    [eq_xy, sum_zero, "wrong sign";
     eq_xy, diff_one, "wrong offset";
     eq_xy, target_zero, "wrong target";
     two_zero, truth, "wrong constant (2 = 0 is not true)";
     two_two, falsity, "wrong constant (2 = 2 is not false)";
     eq_xy, truth, "an open equation is not true"];
  require (not (LIN.real_equivalent int_eq int_diff))
    "the Real-only equation check read an Int equation";
  require (K.real_rewrite schema (node int_eq int_diff) && Z.equal (pending schema int_eq int_diff) Z.zero)
    "the arithmetic fallback did not check an Int equation";
  let real_sort = A.SortApp (A.RealSymbol, []) in
  let real_box = { A.decl_name = "real-box"; domain = []; range = real_sort;
                   interp = Some Z3_Datatype_Syntax.op_constructor; int_params = [Z.zero; Z.zero; Z.zero] } in
  let is_real_box = { A.decl_name = "is-real-box"; domain = [real_sort]; range = A.bool_sort;
                      interp = Some Z3_Datatype_Syntax.op_recognizer; int_params = [Z.zero; Z.zero] } in
  let real_datatype = { Z3_Datatype_Signature.sorts = [real_sort];
                        cases = [{ Z3_Datatype_Signature.constructor = real_box; recognizer = is_real_box;
                                   accessors = [] }] } in
  require (Z3_Datatype_Signature.valid real_datatype && not (K.real_rewrite real_datatype (node eq_xy diff_zero)))
    "a Real equation rewrite was checked on a schema registering a datatype named Real";
  (* the quant-intro leaf: forall p0 p1, the equation p0 = 2 times p1 renormalized *)
  let v0 = A.Var (Z.zero, real_sort) and v1 = A.Var (Z.one, real_sort) in
  let num n = A.App ({ A.decl_name = "num"; domain = []; range = real_sort;
                       interp = Some Z3_Ast_Tags.op_num_rational; int_params = [Z.of_int n; Z.one] }, []) in
  let times a b = A.App ({ A.decl_name = "*"; domain = [real_sort; real_sort]; range = real_sort;
                           interp = Some Z3_Ast_Tags.op_arith_mul; int_params = [] }, [a; b]) in
  let plus a b = A.App ({ A.decl_name = "+"; domain = [real_sort; real_sort]; range = real_sort;
                          interp = Some Z3_Ast_Tags.op_arith_add; int_params = [] }, [a; b]) in
  let equation a b = Z3_Proof_Clause.mk_eq_expr a b in
  let all body = A.Quantifier (A.Forall_k, [real_sort; real_sort], A.bool_sort, body) in
  let entry name formula premises sorts =
    { US.binder_name = name; binder_formula = formula; binder_premises = List.map Z.of_int premises;
      binder_sorts = sorts } in
  let leaf l r =
    let certificate =
      { US.binder_entries = [entry "rewrite" (equation l r) [] None;
                            entry "quant-intro" (equation (all l) (all r)) [0] (Some [real_sort; real_sort])];
        binder_root = Z.one } in
    NR.replay_with true [] certificate (US.Equal (all l, all r)),
    NR.replay [] certificate (US.Equal (all l, all r)) in
  let renormalized = equation (plus v0 (times (num (-2)) v1)) (num 0) in
  let gated, ungated = leaf (equation v0 (times (num 2) v1)) renormalized in
  require (gated = NR.Replayed) "a quant-intro Real equation leaf was not replayed with the Real gate";
  require (ungated = NR.Unreplayed) "a quant-intro Real equation leaf was replayed without the Real gate";
  List.iter (fun (r, name) ->
      require (fst (leaf (equation v0 (times (num 2) v1)) r) = NR.Unreplayed)
        ("a quant-intro Real equation leaf mutant was replayed: " ^ name))
    [equation (plus v0 (times (num 2) v1)) (num 0), "wrong sign";
     equation (plus v0 (times (num (-2)) v1)) (num 1), "wrong offset";
     equation (plus v1 (times (num (-2)) v0)) (num 0), "wrong target"]

(* The Sorted route replays the NNF certificates the producer emits (Z3_Quantifier_NnfReplay): no
   certificate rooted at nnf-neg/nnf-pos is left pending in these proofs (negated exists,
   the synthetic ite/iff/xor/implication/nested-duality probes, a datatype binder; each
   proof has such a certificate), and the replay's own walks are loops at the native stack:
   a 200,000-step chain, a 100,000-ary disjunction and 200,000 nested negations (each
   pending without enough work, replayed with it), a shared term with 2^60 tree nodes
   (pending). The premise-id boundary is structural: forward, self, negative and missing ids
   make the certificate malformed and reject its proof entry; valid earlier and shared ids
   replay; an unsupported rule with valid ids stays pending. *)
let sorted_nnf_replay () =
  let module K = Z3_Proof_Checker in
  let module NR = Z3_Quantifier_NnfReplay in
  let module R = Z3_Proof_Clause in
  let nnf_rooted rule = match rule with
    | US.QuantifierIntroduction c -> NR.nnf_root c
    | _ -> false in
  let sources = [
    "negated-exists", "(declare-fun p (Int) Bool)(assert (not (exists ((x Int)) (p x))))(assert (p 0))";
    "ite", "(declare-fun p (Int) Bool)(declare-const c Bool)\
      (assert (not (ite c (forall ((x Int)) (p x)) (exists ((y Int)) (p y)))))\
      (assert (forall ((x Int)) (p x)))";
    "iff", "(declare-fun p (Int) Bool)(declare-const a Bool)\
      (assert (not (= a (forall ((x Int)) (p x)))))(assert (forall ((x Int)) (p x)))\
      (assert (or a (p 1)))(assert (or a (not (p 2))))";
    "xor", "(declare-fun p (Int) Bool)(declare-fun q (Int Real) Bool)(declare-const a Bool)\
      (assert (xor a (forall ((x Int) (r Real)) (q x r))))(assert (forall ((x Int) (r Real)) (q x r)))\
      (assert (forall ((x Int)) (p x)))(assert (or a (not (p 2))))";
    "xor-under-binder", "(declare-fun p (Int) Bool)(declare-fun q (Int Real) Bool)\
      (assert (forall ((z Int)) (xor (p z) (exists ((x Int) (r Real)) (q x r)))))\
      (assert (forall ((x Int) (r Real)) (not (q x r))))(assert (not (p 3)))";
    "implication", "(declare-fun p (Int) Bool)(declare-fun q (Int Real) Bool)\
      (assert (forall ((z Int)) (not (=> (p z) (exists ((y Int)) (q y 1.0))))))\
      (assert (p 0))(assert (q 3 1.0))";
    "nested-duality", "(declare-fun p (Int) Bool)(declare-fun q (Int Real) Bool)\
      (assert (forall ((w Int)) (not (exists ((x Int) (r Real))\
        (and (q x r) (exists ((x Int)) (and (p x) (p w))))))))(assert (q 1 2.0))(assert (p 3))";
    "datatype-binder", "(declare-datatype T ((C (field Int)) (D)))(declare-fun p (T) Bool)\
      (assert (not (exists ((x T)) (p x))))(assert (p D))";
  ] in
  List.iter (fun (name, source) ->
      let assertions, proof = unsat source in
      let doc, schema = B.marshal_with_datatypes assertions proof in
      require (List.exists (fun e -> nnf_rooted e.PS.rule) doc.PS.entries)
        ("no NNF certificate in the proof: " ^ name);
      let result, diagnostic = K.check_document_epsilon_diagnosed schema doc in
      (match diagnostic with
       | PS.DocumentChecked (_, unmet) ->
         List.iter (fun o ->
             require (not (nnf_rooted o.PS.obligation_rule))
               ("an NNF certificate stayed pending: " ^ name)) unmet
       | PS.DocumentRejected _ -> failwith ("sorted NNF document rejected: " ^ name));
      require (result <> None) ("sorted NNF document has no verdict: " ^ name))
    sources;
  let p = A.App ({ A.decl_name = "p"; domain = []; range = A.bool_sort; interp = None; int_params = [] }, []) in
  let oeq = Z3_Proof_Observation_Syntax.mk_oeq_expr in
  let neg = R.mk_not_expr in
  let entry name formula premises =
    { US.binder_name = name; binder_formula = formula;
      binder_premises = List.map Z.of_int premises; binder_sorts = None } in
  let padding n = List.init n (fun _ -> entry "refl" (R.mk_eq_expr R.true_expr R.true_expr) []) in
  let verdict entries root lhs rhs =
    NR.replay [] { US.binder_entries = entries; binder_root = Z.of_int root } (US.Observational (lhs, rhs)) in
  let twice e = neg (neg e) in
  (* a chain: refl, 200,000 trans steps, the double-negation root *)
  let steps = List.init 200000 (fun k -> entry "trans" (oeq p p) [k; 0]) in
  let chain = entry "refl" (oeq p p) [] :: List.rev_append (List.rev steps) [entry "nnf-neg" (oeq (twice p) p) [200000]] in
  require (verdict chain 200001 (twice p) p = NR.Replayed) "deep NNF chain was not replayed";
  (* a 100,000-ary De Morgan step *)
  let n = 100000 in
  let bools = List.init n (fun _ -> A.bool_sort) in
  let disjunction = A.App ({ A.decl_name = "or"; domain = bools; range = A.bool_sort;
                             interp = Some Z3_Ast_Tags.op_or; int_params = [] }, List.init n (fun _ -> p)) in
  let conjunction = A.App ({ A.decl_name = "and"; domain = bools; range = A.bool_sort;
                             interp = Some Z3_Ast_Tags.op_and; int_params = [] }, List.init n (fun _ -> neg p)) in
  let wide pad =
    verdict (entry "refl" (oeq (neg p) (neg p)) [] ::
             entry "nnf-neg" (oeq (neg disjunction) conjunction) (List.init n (fun _ -> 0)) :: padding pad)
      1 (neg disjunction) conjunction in
  require (wide 200 = NR.Replayed) "wide NNF step was not replayed";
  require (wide 0 = NR.Unreplayed) "wide NNF step was replayed beyond the work budget";
  (* 200,000 nested negations *)
  let rec nested depth acc = if depth = 0 then acc else nested (depth - 1) (neg acc) in
  let deep = nested 200000 p in
  let deep_verdict pad =
    verdict (entry "refl" (oeq deep deep) [] :: entry "nnf-neg" (oeq (twice deep) deep) [0] :: padding pad)
      1 (twice deep) deep in
  require (deep_verdict 800 = NR.Replayed) "deep NNF term was not replayed";
  require (deep_verdict 0 = NR.Unreplayed) "deep NNF term was replayed beyond the work budget";
  (* a DAG whose tree has 2^60 nodes *)
  let shared = { A.decl_name = "shared"; domain = [A.bool_sort; A.bool_sort]; range = A.bool_sort;
                 interp = None; int_params = [] } in
  let rec dag depth acc = if depth = 0 then acc else dag (depth - 1) (A.App (shared, [acc; acc])) in
  let big = dag 60 p in
  require (verdict [entry "refl" (oeq big big) []; entry "nnf-neg" (oeq (twice big) big) [0]] 1 (twice big) big
           = NR.Unreplayed) "exponential NNF term was replayed";
  (* the premise-id boundary on the double negation (not (not p)) ~ p *)
  let double ids = verdict [entry "refl" (oeq p p) []; entry "nnf-neg" (oeq (twice p) p) ids] 1 (twice p) p in
  require (double [0] = NR.Replayed) "valid earlier premise id was not replayed";
  List.iter (fun ids -> require (double ids = NR.Malformed) "invalid premise id was not malformed")
    [[1]; [-1]; [2]; [7]];
  let disjunction2 = A.App ({ A.decl_name = "or"; domain = [A.bool_sort; A.bool_sort]; range = A.bool_sort;
                              interp = Some Z3_Ast_Tags.op_or; int_params = [] }, [p; p]) in
  let conjunction2 = A.App ({ A.decl_name = "and"; domain = [A.bool_sort; A.bool_sort]; range = A.bool_sort;
                              interp = Some Z3_Ast_Tags.op_and; int_params = [] }, [neg p; neg p]) in
  require (verdict [entry "refl" (oeq (neg p) (neg p)) []; entry "nnf-neg" (oeq (neg disjunction2) conjunction2) [0; 0]]
             1 (neg disjunction2) conjunction2 = NR.Replayed) "shared premise id was not replayed";
  require (verdict [entry "apply-def" (oeq p p) []; entry "nnf-neg" (oeq (twice p) p) [0]] 1 (twice p) p = NR.Unreplayed)
    "unsupported rule with valid premise ids was not left pending";
  (* a forward premise id: malformed, and the document rejects that proof entry *)
  let forward = { US.binder_entries = [entry "refl" (oeq p p) [1]; entry "nnf-neg" (oeq (twice p) p) [0]];
                  binder_root = Z.one } in
  require (NR.replay [] forward (US.Observational (twice p, p)) = NR.Malformed) "forward premise id was not malformed";
  let document certificate = { PS.declarations = []; expressions = []; assertions = [R.false_expr];
    entries = [{ PS.rule = US.QuantifierIntroduction certificate; formula = oeq (twice p) p; premise_ids = [] };
               { PS.rule = US.Asserted; formula = R.false_expr; premise_ids = [] }];
    root = Z.one } in
  let with_ids ids = { US.binder_entries = [entry "refl" (oeq p p) []; entry "nnf-neg" (oeq (twice p) p) ids];
                       binder_root = Z.one } in
  let empty = { Z3_Datatype_Signature.sorts = []; cases = [] } in
  List.iter (fun certificate ->
      match K.check_document_epsilon_diagnosed empty (document certificate) with
      | None, PS.DocumentRejected (PS.ProofEntry, Some index, _) ->
        require (Z.equal index Z.zero) "malformed certificate rejected at the wrong entry"
      | _ -> failwith "malformed NNF certificate was not a rejected proof entry")
    [forward; with_ids [1]; with_ids [-1]; with_ids [7]];
  (match K.check_document_epsilon_diagnosed empty (document (with_ids [0])) with
   | Some n, PS.DocumentChecked _ -> require (Z.equal n Z.zero) "valid NNF certificate document left pending"
   | _ -> failwith "valid NNF certificate document was not checked")

(* The regrouping check of quant-intro rewrite leaves (Z3_Quantifier_NnfReplay.regrouped) at native scale.
   The Pulse.Checker.Base-1 shape (or g1 g2 g3 deep) = (or (or g1 g2) (or g3 deep)), where `deep`
   nests alternating and/or 71 levels: the depth-64 and depth-2 propositional checks and the Int
   equivalence all refuse it (the two cuts put their boundaries inside `deep` at different depths),
   the regrouping accepts it and the certificate replays; a 2,000-operand disjunction against its
   left-nested binary form replays, 2,100 operands exceed the 4,096-pop operand walk and are
   refused; an operand with 2^17 tree nodes replays with enough work and is pending without it;
   an operand whose tree has 2^60 nodes is pending (the leaf's charge runs out first); a
   200,000-deep or chain is refused by the walk's pop bound. Distinct deep operands f^d(a) and
   f^d(b) (pointer equality cannot short-circuit them), on the ordered and the order-free path:
   at d = 4,000 they are compared (refused when the leaves differ, accepted for an unshared equal
   copy); at d = 200,000 the depth admission (4,096 levels) refuses them before any comparison. *)
let sorted_quant_intro_regrouping () =
  let module NR = Z3_Quantifier_NnfReplay in
  let module R = Z3_Proof_Clause in
  let module AR = Z3_Arith_Soundness in
  let constant name = A.App ({ A.decl_name = name; domain = []; range = A.bool_sort; interp = None; int_params = [] }, []) in
  let connective name interp args =
    A.App ({ A.decl_name = name; domain = List.map (fun _ -> A.bool_sort) args; range = A.bool_sort;
             interp = Some interp; int_params = [] }, args) in
  let mk_or = connective "or" Z3_Ast_Tags.op_or and mk_and = connective "and" Z3_Ast_Tags.op_and in
  let term = A.BaseSort "Term" in
  let all body = A.Quantifier (A.Forall_k, [term], A.bool_sort, body) in
  let entry name formula premises sorts =
    { US.binder_name = name; binder_formula = formula; binder_premises = List.map Z.of_int premises;
      binder_sorts = sorts } in
  let padding n = List.init n (fun _ -> entry "refl" (R.mk_eq_expr R.true_expr R.true_expr) [] None) in
  let leaf l r pad =
    NR.replay [] { US.binder_entries = entry "rewrite" (R.mk_eq_expr l r) [] None ::
                                      entry "quant-intro" (R.mk_eq_expr (all l) (all r)) [0] (Some [term]) ::
                                      padding pad;
                   binder_root = Z.one } (US.Equal (all l, all r)) in
  let g i = constant ("g" ^ string_of_int i) in
  let rec chain n =
    let level = [constant ("y" ^ string_of_int n); constant ("z" ^ string_of_int n)] in
    if n = 0 then mk_or level
    else if n mod 2 = 0 then mk_or (level @ [chain (n - 1)]) else mk_and (level @ [chain (n - 1)]) in
  let deep = chain 70 in
  let a6_l = mk_or [g 1; g 2; g 3; deep] and a6_r = mk_or [mk_or [g 1; g 2]; mk_or [g 3; deep]] in
  require (not (AR.equivalent a6_l a6_r)) "the Int equivalence accepted a Boolean regrouping";
  require (not (NR.propositional_at (Z.of_int 64) a6_l a6_r)) "the depth-64 check accepted the deep regrouping";
  require (not (NR.propositional_at (Z.of_int 2) a6_l a6_r)) "the depth-2 check accepted the deep regrouping";
  require (NR.regrouped a6_l a6_r && NR.rewrite_ok a6_l a6_r) "the deep regrouping was refused";
  require (leaf a6_l a6_r 0 = NR.Replayed) "the deep regrouping certificate was not replayed";
  require (leaf (mk_and [g 1; mk_and [g 2; g 3]; g 4]) (mk_and [mk_and [g 1; g 2]; mk_and [g 3; g 4]]) 0
           = NR.Replayed) "a nested conjunction was not replayed";
  require (leaf (mk_or [g 1; g 2; g 3]) (mk_or [mk_or [g 1; g 2]; g 4]) 0 = NR.Unreplayed)
    "a regrouping with a wrong operand was replayed";
  let left_nested xs = List.fold_left (fun acc y -> mk_or [acc; y]) (List.hd xs) (List.tl xs) in
  let wide n = let xs = List.init n (fun i -> constant ("p" ^ string_of_int i)) in mk_or xs, left_nested xs in
  let l, r = wide 2000 in
  require (NR.regrouped l r && leaf l r 0 = NR.Replayed) "a 2,000-operand regrouping was not replayed";
  let l, r = wide 2100 in
  require (not (NR.regrouped l r)) "a regrouping beyond the operand walk bound was accepted";
  let shared = { A.decl_name = "shared"; domain = [A.bool_sort; A.bool_sort]; range = A.bool_sort;
                 interp = None; int_params = [] } in
  let rec dag depth acc = if depth = 0 then acc else dag (depth - 1) (A.App (shared, [acc; acc])) in
  let wide_dag = dag 16 (g 1) in
  let l = mk_or [wide_dag; g 2; g 3] and r = mk_or [mk_or [wide_dag; g 2]; g 3] in
  require (leaf l r 2000 = NR.Replayed) "a large operand was not replayed";
  require (leaf l r 0 = NR.Unreplayed) "a large operand was replayed beyond the work budget";
  let big = dag 60 (g 1) in
  require (leaf (mk_or [big; g 2]) (mk_or [mk_or [big]; g 2]) 40 = NR.Unreplayed)
    "an exponential operand was replayed";
  let rec or_chain depth acc = if depth = 0 then acc else or_chain (depth - 1) (mk_or [acc; g 2]) in
  require (not (NR.regrouped (or_chain 200000 (g 1)) (mk_or [g 1; g 2])))
    "a 200,000-deep or chain was regrouped beyond the operand walk bound";
  let f = { A.decl_name = "f"; domain = [A.bool_sort]; range = A.bool_sort; interp = None; int_params = [] } in
  let rec applied depth acc = if depth = 0 then acc else applied (depth - 1) (A.App (f, [acc])) in
  let a = constant "a" and b = constant "b" in
  let ordered x y = mk_or [x; g 2; g 3], mk_or [mk_or [y; g 2]; g 3] in
  let unordered x y = mk_or [x; g 2; g 3], mk_or [g 3; mk_or [g 2; y]] in
  List.iter (fun (shape, name) ->
      let l, r = shape (applied 4000 a) (applied 4000 b) in
      require (not (NR.regrouped l r) && leaf l r 0 = NR.Unreplayed)
        ("distinct 4,000-deep operands were regrouped: " ^ name);
      let l, r = shape (applied 4000 a) (applied 4000 a) in
      require (NR.regrouped l r && leaf l r 0 = NR.Replayed)
        ("unshared equal 4,000-deep operands were not regrouped: " ^ name);
      let l, r = shape (applied 200000 a) (applied 200000 b) in
      require (not (NR.regrouped l r)) ("distinct 200,000-deep operands were regrouped: " ^ name);
      let l, r = shape (applied 200000 a) (applied 200000 a) in
      require (not (NR.regrouped l r)) ("operands beyond the depth admission were regrouped: " ^ name))
    [ordered, "ordered"; unordered, "order-free"]

(* The ITE laws of quant-intro rewrite leaves (Z3_Quantifier_NnfReplay.ite_rewritten) at native scale, on the
   normal stack. At sort Term, under a congruence and a quant-intro over [Term], the negated
   condition (both orientations), the then merge by `or` and the else merge by a flattened `and`
   replay, and so do the laws at an array and an Int result sort; their mutants (the merged
   branches swapped, the negation dropped, `and` for `or`, a counterfeit `if` and a counterfeit
   `or`) are pending, and none of them is accepted by the Int equivalence. Distinct guards
   f^d(a) and f^d(b), which pointer equality cannot short-circuit: at d = 4,000 they are compared
   (refused when they differ, accepted for an unshared equal copy); at d = 200,000 the depth
   admission (4,096 levels) refuses them before any comparison. A shared guard with 2^16 tree
   nodes replays with enough work and is pending without it; a shared guard whose tree has 2^60
   nodes is pending (the leaf's charge runs out first). *)
let sorted_quant_intro_ite_laws () =
  let module NR = Z3_Quantifier_NnfReplay in
  let module R = Z3_Proof_Clause in
  let module T = Z3_Semantics_Core in
  let module AR = Z3_Arith_Soundness in
  let term = A.BaseSort "Term" in
  let constant name sort = A.App ({ A.decl_name = name; domain = []; range = sort; interp = None; int_params = [] }, []) in
  let connective name interp args =
    A.App ({ A.decl_name = name; domain = List.map (fun _ -> A.bool_sort) args; range = A.bool_sort;
             interp = Some interp; int_params = [] }, args) in
  let mk_or = connective "or" Z3_Ast_Tags.op_or and mk_and = connective "and" Z3_Ast_Tags.op_and in
  let ite c x y = A.App (T.ite_decl (A.get_sort x), [c; x; y]) in
  let all body = A.Quantifier (A.Forall_k, [term], A.bool_sort, body) in
  let entry name formula premises sorts =
    { US.binder_name = name; binder_formula = formula; binder_premises = List.map Z.of_int premises;
      binder_sorts = sorts } in
  let padding n = List.init n (fun _ -> entry "refl" (R.mk_eq_expr R.true_expr R.true_expr) [] None) in
  let leaf l r pad =
    let h = constant "h" (A.get_sort l) in
    let el = R.mk_eq_expr h l and er = R.mk_eq_expr h r in
    NR.replay [] { US.binder_entries = entry "rewrite" (R.mk_eq_expr l r) [] None ::
                                      entry "monotonicity" (R.mk_eq_expr el er) [0] None ::
                                      entry "quant-intro" (R.mk_eq_expr (all el) (all er)) [1] (Some [term]) ::
                                      padding pad;
                   binder_root = Z.of_int 2 } (US.Equal (all el, all er)) in
  let c i = constant ("c" ^ string_of_int i) A.bool_sort in
  let neg = R.mk_not_expr in
  let x = A.Var (Z.zero, term) and y = constant "y" term in
  let laws x y = [
    ite (neg (c 1)) x y, ite (c 1) y x;
    ite (c 1) x y, ite (neg (c 1)) y x;
    ite (c 1) x (ite (c 2) x y), ite (mk_or [c 1; c 2]) x y;
    ite (mk_and [c 1; c 3]) (ite (mk_and [c 2; c 4]) x y) y, ite (mk_and [c 1; c 3; c 2; c 4]) x y] in
  let arr = A.ArraySort ([(A.SortApp (A.IntSymbol, []))], term) and int_s = (A.SortApp (A.IntSymbol, [])) in
  List.iter (fun (l, r) ->
      require (NR.ite_rewritten l r && NR.rewrite_ok l r) "an ITE law was refused";
      require (A.get_sort l = int_s || not (AR.equivalent l r)) "the Int equivalence accepted a non-Int ITE law";
      require (leaf l r 0 = NR.Replayed) "an ITE law certificate was not replayed")
    (laws x y @ laws (constant "a1" arr) (constant "a2" arr) @ laws (constant "i1" int_s) (constant "i2" int_s));
  let twin_if = { A.decl_name = "if"; domain = [A.bool_sort; term; term]; range = term; interp = None; int_params = [] } in
  let fake_or = { A.decl_name = "or"; domain = [A.bool_sort; A.bool_sort]; range = A.bool_sort; interp = None; int_params = [] } in
  List.iter (fun (l, r, name) ->
      require (not (NR.rewrite_ok l r) && leaf l r 0 = NR.Unreplayed) ("an ITE mutant was replayed: " ^ name))
    [ite (c 1) x (ite (c 2) x y), ite (mk_or [c 1; c 2]) y x, "swapped branches";
     ite (neg (c 1)) x y, ite (c 1) x y, "opposite guard";
     ite (c 1) x (ite (c 2) x y), ite (mk_and [c 1; c 2]) x y, "and for or";
     A.App (twin_if, [neg (c 1); x; y]), A.App (twin_if, [c 1; y; x]), "counterfeit if";
     ite (c 1) x (ite (c 2) x y), ite (A.App (fake_or, [c 1; c 2])) x y, "counterfeit or"];
  let f = { A.decl_name = "f"; domain = [A.bool_sort]; range = A.bool_sort; interp = None; int_params = [] } in
  let rec applied depth acc = if depth = 0 then acc else applied (depth - 1) (A.App (f, [acc])) in
  let a = c 10 and b = c 11 in
  let swap g g' = ite (neg g) x y, ite g' y x in
  let l, r = swap (applied 4000 a) (applied 4000 b) in
  require (not (NR.ite_rewritten l r)) "distinct 4,000-deep guards were accepted";
  require (leaf l r 200 = NR.Unreplayed) "distinct 4,000-deep guards were replayed";
  let l, r = swap (applied 4000 a) (applied 4000 a) in
  require (NR.ite_rewritten l r) "unshared equal 4,000-deep guards were refused";
  require (leaf l r 200 = NR.Replayed) "unshared equal 4,000-deep guards were not replayed";
  let l, r = swap (applied 200000 a) (applied 200000 b) in
  require (not (NR.ite_rewritten l r)) "distinct 200,000-deep guards were accepted";
  let l, r = swap (applied 200000 a) (applied 200000 a) in
  require (not (NR.ite_rewritten l r)) "guards beyond the depth admission were accepted";
  let shared = { A.decl_name = "shared"; domain = [A.bool_sort; A.bool_sort]; range = A.bool_sort;
                 interp = None; int_params = [] } in
  let rec dag depth acc = if depth = 0 then acc else dag (depth - 1) (A.App (shared, [acc; acc])) in
  let wide = dag 16 a in
  let l, r = swap wide wide in
  require (leaf l r 2000 = NR.Replayed) "a large shared guard was not replayed";
  require (leaf l r 0 = NR.Unreplayed) "a large shared guard was replayed beyond the work budget";
  let big = dag 60 a in
  let l, r = swap big big in
  require (leaf l r 40 = NR.Unreplayed) "an exponential shared guard was replayed"

(* The producer's premise-free closed ITE `rewrite` steps (Z3_Proof_Checker.ite_rewrite): the
   else-branch merge by `and` and the then-branch merge by `or` at an uninterpreted sort, at Int
   and at a datatype are certified on the Sorted route (check_document_epsilon). On the marshalled
   producer node itself, swapped branches, `or` for `and`, the opposite inner guard, a counterfeit
   ite and a same-spelled twin branch stay pending, and the node is also checked on a schema
   registering a datatype named Real (the Real gate closed: no Real law is read). *)
let sorted_direct_ite_rewrites () =
  let module K = Z3_Proof_Checker in
  let module NR = Z3_Quantifier_NnfReplay in
  let module R = Z3_Proof_Clause in
  let header sort =
    "(declare-const c Bool)(declare-const d Bool)(declare-const x " ^ sort ^ ")(declare-const y " ^ sort ^ ")" in
  let else_merge = "(assert (not (= (ite c (ite d x y) y) (ite (and c d) x y))))" in
  let then_merge = "(assert (not (= (ite c x (ite d x y)) (ite (or c d) x y))))" in
  let ite_step e = match US.classify_fact e.PS.formula with
    | Some (US.Equal (l, r)) when e.PS.rule = US.RewriteRule && NR.ite_rewritten l r -> Some (l, r)
    | _ -> None in
  let certified name source =
    let assertions, proof = unsat source in
    let doc, schema = B.marshal_with_datatypes assertions proof in
    require (List.exists (fun e -> ite_step e <> None) doc.PS.entries) (name ^ ": no closed ITE rewrite step");
    require (K.check_document_epsilon schema doc = Some Z.zero) (name ^ ": the ITE refutation was not certified");
    List.find_map ite_step doc.PS.entries |> Option.get, schema in
  let uninterpreted = "(declare-sort U 0)" ^ header "U" in
  let (l, r), schema = certified "uninterpreted-else" (uninterpreted ^ else_merge) in
  ignore (certified "uninterpreted-then" (uninterpreted ^ then_merge));
  ignore (certified "int-else" (header "Int" ^ else_merge));
  ignore (certified "datatype-then" ("(declare-datatypes ((B 0)) (((mk (f Int)))))" ^ header "B" ^ then_merge));
  let node rhs = { US.kind = US.RewriteRule; conclusion = US.Equal (l, rhs); premises = [] } in
  let pending schema rhs = match K.check_node schema [] (node rhs) with
    | Some (_, pending) -> pending
    | None -> failwith "a well-sorted ITE rewrite node was rejected" in
  require (K.ite_rewrite (node r) && Z.equal (pending schema r) Z.zero) "the producer's ITE rewrite node was not checked";
  let real_sort = (A.SortApp (A.RealSymbol, [])) in
  let real_box = { A.decl_name = "real-box"; domain = []; range = real_sort;
                   interp = Some Z3_Datatype_Syntax.op_constructor; int_params = [Z.zero; Z.zero; Z.zero] } in
  let is_real_box = { A.decl_name = "is-real-box"; domain = [real_sort]; range = A.bool_sort;
                      interp = Some Z3_Datatype_Syntax.op_recognizer; int_params = [Z.zero; Z.zero] } in
  let real_datatype = { Z3_Datatype_Signature.sorts = [real_sort];
                        cases = [{ Z3_Datatype_Signature.constructor = real_box; recognizer = is_real_box;
                                   accessors = [] }] } in
  require (Z3_Datatype_Signature.valid real_datatype && not (Z3_Arith_Real_Semantics.real_primitive real_datatype))
    "the Real datatype schema does not close the Real gate";
  require (Z.equal (pending real_datatype r) Z.zero) "the ITE rewrite node read the Real gate";
  let f, guard, x, y = match r with
    | A.App (f, [guard; x; y]) -> f, guard, x, y
    | _ -> failwith "expected (ite (and c d) x y)" in
  let conj, c, d = match guard with
    | A.App (conj, [c; d]) -> conj, c, d
    | _ -> failwith "expected (and c d)" in
  let disj = { conj with A.decl_name = "or"; interp = Some Z3_Ast_Tags.op_or } in
  let twin = match x with
    | A.App (k, []) -> A.App ({ k with A.int_params = [Z.of_int 7] }, [])
    | _ -> failwith "expected the constant x" in
  List.iter (fun (rhs, name) ->
      require (not (K.ite_rewrite (node rhs)) && Z.gt (pending schema rhs) Z.zero)
        ("an ITE rewrite mutant was checked: " ^ name))
    [A.App (f, [guard; y; x]), "swapped branches";
     A.App (f, [A.App (disj, [c; d]); x; y]), "or for and";
     A.App (f, [A.App (conj, [c; R.mk_not_expr d]); x; y]), "opposite inner guard";
     A.App ({ f with A.interp = None }, [guard; x; y]), "counterfeit ite";
     A.App (f, [guard; twin; y]), "twin branch"]

(* The Int product factor permutation (Z3_Quantifier_NnfReplay.product_permuted) at native scale, on the normal
   stack, on both Sorted paths. Quant-intro leaves under two Int binders: the captured
   FStar.Math.Euclid-1 leaf p1 * p0 ~ p0 * p1, nested reorders and regroupings, repeated
   factors and numerals replay; x*y ~ x*x, a wrong repeated factor, coefficient and sign changes,
   a shifted index, a same-spelled twin and look-alike `*` declarations are pending. 64 factors
   (one n-ary node, or a left-nested binary chain) are accepted in reverse order; 65 factors and a
   100,000-argument product are refused by the factor bound, and a product candidate with a
   100,000-sort domain by its bounded admission; 5,000 nested unary products exceed the 4,096-pop
   walk. A 100,000-argument opaque factor (one factor, its lists never read by the admission), a
   factor over a 1,000-deep array sort, and 64 unshared copies of a 4,000-deep factor (one copy
   changed: refused) are compared exactly; a look-alike `*` over array sorts is not opened. The
   inputs' sizes bound the work, not the leaf charge, for declaration names and sort lists.
   Distinct factors f^d(a) and f^d(b), which pointer equality cannot
   short-circuit: at d = 4,000 they are compared (refused when they differ, accepted for an
   unshared equal copy); at d = 200,000 the depth admission (4,096 levels) refuses them. A shared
   factor with 2^16 tree nodes replays with enough work and is pending without it; one with 2^60
   tree nodes is pending (the leaf's charge runs out first) and is refused by the depth walk's pop
   bound. Closed premise-free RewriteRule nodes (Z3_Proof_Checker.product_rewrite) of the closed laws
   and of the 4,000-deep equal factors are checked with no obligation; x*y = x*x keeps one. *)
let sorted_int_factor_permutation () =
  let module NR = Z3_Quantifier_NnfReplay in
  let module R = Z3_Proof_Clause in
  let module K = Z3_Proof_Checker in
  let int_s = (A.SortApp (A.IntSymbol, [])) and real_s = (A.SortApp (A.RealSymbol, [])) in
  let constant ?(params = []) ?(sort = int_s) name =
    A.App ({ A.decl_name = name; domain = []; range = sort; interp = None; int_params = List.map Z.of_int params }, []) in
  let native_mul = { A.decl_name = "*"; domain = [int_s; int_s]; range = int_s; interp = Some Z3_Ast_Tags.op_mul;
                     int_params = [] } in
  let mul a b = A.App (native_mul, [a; b]) in
  let times args = A.App ({ A.decl_name = "*"; domain = List.map (fun _ -> int_s) args; range = int_s;
                            interp = Some Z3_Ast_Tags.op_arith_mul; int_params = [] }, args) in
  let num n = A.App ({ A.decl_name = "num"; domain = []; range = int_s; interp = Some Z3_Ast_Tags.op_num_rational;
                       int_params = [Z.of_int n; Z.one] }, []) in
  let le a b = A.App ({ A.decl_name = "<="; domain = [int_s; int_s]; range = A.bool_sort;
                        interp = Some Z3_Ast_Tags.op_arith_le; int_params = [] }, [a; b]) in
  let all body = A.Quantifier (A.Forall_k, [int_s; int_s], A.bool_sort, body) in
  let entry name formula premises sorts =
    { US.binder_name = name; binder_formula = formula; binder_premises = List.map Z.of_int premises;
      binder_sorts = sorts } in
  let padding n = List.init n (fun _ -> entry "refl" (R.mk_eq_expr R.true_expr R.true_expr) [] None) in
  let leaf l r pad =
    let bl = le l (num 0) and br = le r (num 0) in
    NR.replay [] { US.binder_entries = entry "rewrite" (R.mk_eq_expr l r) [] None ::
                                      entry "monotonicity" (R.mk_eq_expr bl br) [0] None ::
                                      entry "quant-intro" (R.mk_eq_expr (all bl) (all br)) [1] (Some [int_s; int_s]) ::
                                      padding pad;
                   binder_root = Z.of_int 2 } (US.Equal (all bl, all br)) in
  let node l r = { US.kind = US.RewriteRule; conclusion = US.Equal (l, r); premises = [] } in
  let core = { Z3_Datatype_Signature.sorts = []; cases = [] } in
  let pending l r = match K.check_node core [] (node l r) with
    | Some (_, n) -> Z.to_int n
    | None -> failwith "a well-sorted product rewrite node was rejected" in
  let i0 = A.Var (Z.zero, int_s) and i1 = A.Var (Z.one, int_s) in
  let x = constant "x" and y = constant "y" and z = constant "z" in
  let open_laws = [
    mul i1 i0, mul i0 i1;
    mul (mul i1 i0) i1, mul i1 (mul i0 i1);
    times [i1; i0; num 3], mul (mul (num 3) i0) i1 ] in
  let closed_laws = [
    mul x y, mul y x;
    mul (mul x y) z, times [z; y; x];
    mul x (mul y z), mul (mul x y) z;
    mul (mul x x) y, mul x (mul y x);
    mul (num (-1)) (mul x y), mul (mul y (num (-1))) x ] in
  List.iter (fun (l, r) ->
      require (NR.product_permuted l r && NR.rewrite_ok l r) "a factor permutation was refused";
      require (leaf l r 0 = NR.Replayed) "a factor permutation certificate was not replayed")
    (open_laws @ closed_laws);
  List.iter (fun (l, r) ->
      require (K.product_rewrite (node l r) && pending l r = 0) "a closed factor permutation node was not checked")
    closed_laws;
  (* a sort merely NAMED Int (an opaque declaration identity) has no Int semantics: no factor permutation *)
  let named_int = A.BaseSort "Int" in
  let named_mul p q = A.App ({ native_mul with A.domain = [named_int; named_int]; range = named_int }, [p; q]) in
  let nx = constant ~sort:named_int "x" and ny = constant ~sort:named_int "y" in
  require (not (NR.product_permuted (named_mul nx ny) (named_mul ny nx)) &&
           not (K.product_rewrite (node (named_mul nx ny) (named_mul ny nx))))
    "a product over a sort merely named Int was permuted";
  let mul_param a b = A.App ({ native_mul with A.int_params = [Z.zero] }, [a; b]) in
  let mul_free a b = A.App ({ native_mul with A.interp = None }, [a; b]) in
  let rmul a b = A.App ({ A.decl_name = "*"; domain = [real_s; real_s]; range = real_s;
                          interp = Some Z3_Ast_Tags.op_arith_mul; int_params = [] }, [a; b]) in
  let c = constant ~sort:real_s "c" and d = constant ~sort:real_s "d" in
  List.iter (fun (l, r, name) ->
      require (not (NR.product_permuted l r)) ("a factor permutation mutant was accepted: " ^ name);
      require (A.get_sort l <> int_s || A.get_sort r <> int_s || leaf l r 0 = NR.Unreplayed)
        ("a factor permutation mutant was replayed: " ^ name))
    [mul i1 i0, mul i1 i1, "x*y ~ x*x";
     mul (mul i1 i1) i0, mul (mul i1 i0) i0, "wrong repeated factor";
     mul (num 2) (mul i1 i0), mul (num 3) (mul i0 i1), "coefficient changed";
     mul (num (-1)) (mul i1 i0), mul i0 i1, "sign dropped";
     mul i1 i0, mul i0 i0, "shifted index";
     mul x y, mul y (constant ~params:[7] "x"), "twin constant";
     mul_param x y, mul_param y x, "look-alike * with a parameter";
     mul_free x y, mul_free y x, "uninterpreted look-alike *";
     rmul c d, rmul d c, "Real product"];
  require (pending (mul x y) (mul x x) = 1 && not (K.product_rewrite (node (mul x y) (mul x x))))
    "the closed x*y = x*x node was checked";
  let vs n = List.init n (fun k -> constant ~params:[k] "v") in
  let chain xs = List.fold_left mul (List.hd xs) (List.tl xs) in
  require (NR.product_permuted (times (vs 64)) (times (List.rev (vs 64)))) "64 factors were refused";
  require (NR.product_permuted (chain (vs 64)) (chain (List.rev (vs 64)))) "a 64-factor chain was refused";
  require (not (NR.product_permuted (times (vs 65)) (times (List.rev (vs 65))))) "65 factors were accepted";
  require (not (NR.product_permuted (chain (vs 65)) (chain (List.rev (vs 65))))) "a 65-factor chain was accepted";
  let wide = times (vs 100000) in
  require (not (NR.product_permuted wide wide)) "a 100,000-factor product was accepted";
  let rec unary depth acc = if depth = 0 then acc else unary (depth - 1) (times [acc]) in
  require (NR.product_permuted (unary 4000 x) x) "4,000 nested unary products were refused";
  require (not (NR.product_permuted (unary 5000 x) x)) "5,000 nested unary products exceeded no bound";
  let long_domain = { native_mul with A.domain = List.init 100000 (fun _ -> int_s) } in
  require (not (NR.product_permuted (A.App (long_domain, [x; y])) (A.App (long_domain, [y; x]))))
    "a product candidate with a 100,000-sort domain was opened";
  let g = { A.decl_name = "g"; domain = List.init 100000 (fun _ -> int_s); range = int_s; interp = None; int_params = [] } in
  let opaque () = A.App (g, List.init 100000 (fun k -> constant ~params:[k] "w")) in
  require (NR.product_permuted (mul (opaque ()) y) (mul y (opaque ())))
    "an unshared 100,000-argument opaque factor was refused";
  let rec nested depth acc = if depth = 0 then acc else nested (depth - 1) (A.ArraySort ([int_s], acc)) in
  let deep_sort = nested 1000 int_s in
  let arr k = constant ~sort:deep_sort ~params:[k] "arr" in
  let h = { A.decl_name = "h"; domain = [deep_sort]; range = int_s; interp = None; int_params = [] } in
  require (NR.product_permuted (mul (A.App (h, [arr 0])) y) (mul y (A.App (h, [arr 0]))))
    "a factor over a 1,000-deep array sort was refused";
  let array_mul = { native_mul with A.domain = [deep_sort; deep_sort] } in
  require (not (NR.product_permuted (A.App (array_mul, [arr 0; arr 1])) (A.App (array_mul, [arr 1; arr 0]))))
    "a look-alike * over array sorts was opened";
  let f = { A.decl_name = "f"; domain = [int_s]; range = int_s; interp = None; int_params = [] } in
  let rec applied depth acc = if depth = 0 then acc else applied (depth - 1) (A.App (f, [acc])) in
  let a = constant "a" and b = constant "b" in
  let copies k = times (List.init 64 (fun i -> applied 4000 (if i = k then b else a))) in
  require (NR.product_permuted (copies 64) (copies 64))
    "64 unshared equal 4,000-deep factors were refused";
  require (not (NR.product_permuted (copies 64) (copies 63)))
    "a multiset of deep factors with one changed copy was accepted";
  let swap p q = mul p y, mul y q in
  let l, r = swap (applied 4000 a) (applied 4000 b) in
  require (not (NR.product_permuted l r) && leaf l r 200 = NR.Unreplayed) "distinct 4,000-deep factors were accepted";
  let l, r = swap (applied 4000 a) (applied 4000 a) in
  require (NR.product_permuted l r && leaf l r 200 = NR.Replayed) "unshared equal 4,000-deep factors were refused";
  require (pending l r = 0) "a closed node with equal 4,000-deep factors was not checked";
  let l, r = swap (applied 200000 a) (applied 200000 b) in
  require (not (NR.product_permuted l r)) "distinct 200,000-deep factors were accepted";
  let l, r = swap (applied 200000 a) (applied 200000 a) in
  require (not (NR.product_permuted l r)) "factors beyond the depth admission were accepted";
  let shared = { A.decl_name = "shared"; domain = [int_s; int_s]; range = int_s; interp = None; int_params = [] } in
  let rec dag depth acc = if depth = 0 then acc else dag (depth - 1) (A.App (shared, [acc; acc])) in
  let l, r = swap (dag 16 a) (dag 16 a) in
  require (leaf l r 2000 = NR.Replayed) "a large shared factor was not replayed";
  require (leaf l r 0 = NR.Unreplayed) "a large shared factor was replayed beyond the work budget";
  let l, r = swap (dag 60 a) (dag 60 a) in
  require (leaf l r 40 = NR.Unreplayed) "an exponential shared factor was replayed";
  require (not (NR.product_permuted l r)) "an exponential shared factor passed the depth walk"

(* The producer's own steps: Z3 rewrites y * x to x * y and (x * y) * z to the ternary x * y * z
   as premise-free closed `rewrite` nodes under a congruence (the first two sources below), and a
   product leaf inside a quant-intro certificate (the third: the body of a universal over Int
   binders). Each refutation is certified on the Sorted route (check_document_epsilon); every
   closed product rewrite node is checked directly by Z3_Proof_Checker.product_rewrite; arithmetic
   rewrites may also accept it. On the marshalled node, x*y ~ x*x, a twin factor and a look-alike `*`
   stay pending. *)
let sorted_direct_product_rewrites () =
  let module K = Z3_Proof_Checker in
  let module NR = Z3_Quantifier_NnfReplay in
  let product_step e = match US.classify_fact e.PS.formula with
    | Some (US.Equal (l, r)) when e.PS.rule = US.RewriteRule && NR.product_permuted l r && l <> r -> Some (l, r)
    | _ -> None in
  let product_leaf b = b.US.binder_name = "rewrite" &&
    (match US.classify_fact b.US.binder_formula with
     | Some (US.Equal (l, r)) -> NR.product_permuted l r && l <> r
     | _ -> false) in
  let quantified_leaf e = match e.PS.rule with
    | US.QuantifierIntroduction c -> List.exists product_leaf c.US.binder_entries
    | _ -> false in
  let certified name source =
    let assertions, proof = unsat source in
    let doc, schema = B.marshal_with_datatypes assertions proof in
    require (K.check_document_epsilon schema doc = Some Z.zero) (name ^ ": the product refutation was not certified");
    List.filter_map product_step doc.PS.entries, List.exists quantified_leaf doc.PS.entries, schema in
  let header = "(declare-const x Int)(declare-const y Int)(declare-const z Int)" in
  let steps_a, _, schema = certified "commuted" (header ^ "(assert (not (= (* x y) (* y x))))") in
  let steps_b, _, _ = certified "regrouped" (header ^ "(assert (not (= (* x (* z y)) (* (* y x) z))))") in
  let _, leaf_c, _ = certified "quantified"
      "(declare-fun f (Int Int) Bool)(assert (forall ((p0 Int) (p1 Int)) (f p0 (* p1 p0))))\
       (assert (not (forall ((p0 Int) (p1 Int)) (f p0 (* p0 p1)))))" in
  require (steps_a <> [] && steps_b <> []) "no closed product rewrite step was produced";
  require leaf_c "no quant-intro certificate with a product leaf was produced";
  let node l r = { US.kind = US.RewriteRule; conclusion = US.Equal (l, r); premises = [] } in
  List.iter (fun (l, r) ->
      let n = node l r in
      require (K.product_rewrite n) "a producer product rewrite node was refused";
      require (not (K.ite_rewrite n) &&
               not (K.consequence schema [] (K.proposition n.US.conclusion)))
        "a producer product rewrite node was already checked by an unrelated kernel";
      match K.check_node schema [] n with
      | Some (_, pending) -> require (Z.equal pending Z.zero) "a producer product rewrite node stayed open"
      | None -> failwith "a producer product rewrite node was rejected")
    (steps_a @ steps_b);
  let l, r = List.hd steps_a in
  let x, y, mul = match r with
    | A.App (mul, [x; y]) -> x, y, mul
    | _ -> failwith "expected (* x y)" in
  let twin = match x with
    | A.App (k, []) -> A.App ({ k with A.int_params = [Z.of_int 7] }, [])
    | _ -> failwith "expected the constant x" in
  List.iter (fun (rhs, name) ->
      match K.check_node schema [] (node l rhs) with
      | Some (_, pending) ->
          require (not (K.product_rewrite (node l rhs)) && Z.gt pending Z.zero)
            ("a product rewrite mutant was checked: " ^ name)
      | None -> failwith "a well-sorted product rewrite mutant was rejected")
    [A.App (mul, [x; x]), "x*y ~ x*x";
     A.App (mul, [twin; y]), "twin factor";
     A.App ({ mul with A.int_params = [Z.zero] }, [x; y]), "look-alike *"]

(* elim-unused (Z3_Quantifier_NnfReplay.unused_eliminated) at native scale, on the normal stack, on both
   Sorted paths. Quant-intro leaves under an Int binder: the captured (forall [Term^k] true) = true
   for k = 1, 21 and 64, an unused Term binder over a use of the outer Int binder (lowered), a kept
   binder renumbered and a 4,000-deep body replay, and a 100,000-argument body is accepted; a
   200,000-deep body is refused by the depth admission; 65 binders, a dropped used binder, nothing
   removed, a changed kind and the reversed orientation are pending. The producer's own closed
   elim-unused steps (z3 elim_unused_vars on asserted quantifiers with unused binders) are checked
   as premise-free ElimUnused nodes by Z3_Proof_Checker.unused_elimination and by no other kernel of
   check_node_cached; under the RewriteRule label, reversed, or with the target true, they stay
   open. *)
let sorted_elim_unused () =
  let module NR = Z3_Quantifier_NnfReplay in
  let module R = Z3_Proof_Clause in
  let module K = Z3_Proof_Checker in
  let int_s = A.BaseSort "Int" and term = A.BaseSort "Term" in
  let forall_ bs body = A.Quantifier (A.Forall_k, bs, A.bool_sort, body) in
  let exists_ bs body = A.Quantifier (A.Exists_k, bs, A.bool_sort, body) in
  let pred name sort x = A.App ({ A.decl_name = name; domain = [sort]; range = A.bool_sort; interp = None;
                                  int_params = [] }, [x]) in
  let pi = pred "pi" int_s and pt = pred "pt" term in
  let mk_or args = A.App ({ A.decl_name = "or"; domain = List.map (fun _ -> A.bool_sort) args; range = A.bool_sort;
                            interp = Some Z3_Ast_Tags.op_or; int_params = [] }, args) in
  let entry name formula premises sorts =
    { US.binder_name = name; binder_formula = formula; binder_premises = List.map Z.of_int premises;
      binder_sorts = sorts } in
  let padding n = List.init n (fun _ -> entry "refl" (R.mk_eq_expr R.true_expr R.true_expr) [] None) in
  let i0 = A.Var (Z.zero, int_s) in
  let leaf q e pad =
    let inner x = mk_or [pi i0; x] in
    NR.replay [] { US.binder_entries = entry "elim-unused" (R.mk_eq_expr q e) [] None ::
                                      entry "monotonicity" (R.mk_eq_expr (inner q) (inner e)) [0] None ::
                                      entry "quant-intro" (R.mk_eq_expr (forall_ [int_s] (inner q)) (forall_ [int_s] (inner e)))
                                        [1] (Some [int_s]) :: padding pad;
                   binder_root = Z.of_int 2 } (US.Equal (forall_ [int_s] (inner q), forall_ [int_s] (inner e))) in
  let terms k = List.init k (fun _ -> term) in
  let f = { A.decl_name = "f"; domain = [int_s]; range = int_s; interp = None; int_params = [] } in
  let rec applied depth acc = if depth = 0 then acc else applied (depth - 1) (A.App (f, [acc])) in
  let wide = A.App ({ A.decl_name = "w"; domain = List.init 100000 (fun _ -> int_s); range = A.bool_sort; interp = None;
                      int_params = [] }, List.init 100000 (fun _ -> A.Var (Z.one, int_s))) in
  List.iter (fun (q, e, pad, name) ->
      require (NR.unused_eliminated q e && leaf q e pad = NR.Replayed) ("an elim-unused leaf was not replayed: " ^ name))
    [forall_ [term] R.true_expr, R.true_expr, 0, "captured, one binder";
     forall_ (terms 21) R.true_expr, R.true_expr, 0, "captured, 21 binders";
     forall_ (terms 64) R.true_expr, R.true_expr, 0, "64 binders";
     forall_ [term] (pi (A.Var (Z.one, int_s))), pi i0, 0, "free index lowered";
     exists_ [int_s; term] (pt (A.Var (Z.zero, term))), exists_ [term] (pt (A.Var (Z.zero, term))), 0, "kept binder";
     forall_ [term] (pi (applied 4000 (A.Var (Z.one, int_s)))), pi (applied 4000 i0), 200, "4,000-deep body"];
  require (NR.unused_eliminated (forall_ [term] wide)
             (A.App ((match wide with A.App (w, _) -> w | _ -> failwith "w"), List.init 100000 (fun _ -> i0))))
    "an elim-unused step over a 100,000-argument body was refused";
  require (not (NR.unused_eliminated (forall_ [term] (pi (applied 200000 (A.Var (Z.one, int_s))))) (pi (applied 200000 i0))))
    "an elim-unused step beyond the depth admission was accepted";
  List.iter (fun (q, e, name) ->
      require (not (NR.unused_eliminated q e)) ("an elim-unused mutant was accepted: " ^ name);
      require (leaf q e 0 = NR.Unreplayed) ("an elim-unused mutant was replayed: " ^ name))
    [forall_ (terms 65) R.true_expr, R.true_expr, "65 binders";
     forall_ [int_s] (pi (A.Var (Z.zero, int_s))), R.true_expr, "dropped used binder";
     forall_ [term] (pi (A.Var (Z.one, int_s))), forall_ [term] (pi (A.Var (Z.one, int_s))), "nothing removed";
     exists_ [int_s; term] (pt (A.Var (Z.zero, term))), forall_ [term] (pt (A.Var (Z.zero, term))), "kind changed";
     R.true_expr, forall_ [term] R.true_expr, "reversed orientation"];
  let elim_step e = match US.classify_fact e.PS.formula with
    | Some (US.Equal (q, r)) when e.PS.rule = US.ElimUnused -> Some (q, r)
    | _ -> None in
  let steps source =
    let assertions, proof = unsat source in
    let doc, schema = B.marshal_with_datatypes assertions proof in
    List.filter_map elim_step doc.PS.entries, schema in
  let steps_d, schema = steps "(declare-fun p (Int) Bool)(declare-sort U 0)\
                               (assert (forall ((x Int) (u U) (y Int)) (p y)))(assert (not (p 0)))" in
  let steps_h, _ = steps "(declare-fun p (Int) Bool)(assert (forall ((x Int) (z Int)) (p z)))(assert (not (p 1)))" in
  require (steps_d <> [] && steps_h <> []) "no closed elim-unused step was produced";
  let node kind q r = { US.kind = kind; conclusion = US.Equal (q, r); premises = [] } in
  let pending kind q r = match K.check_node schema [] (node kind q r) with
    | Some (_, n) -> Z.to_int n
    | None -> failwith "a well-sorted elim-unused node was rejected" in
  List.iter (fun (q, r) ->
      let n = node US.ElimUnused q r in
      require (K.unused_elimination n && pending US.ElimUnused q r = 0) "a producer elim-unused node was not checked";
      require (not (K.consequence schema [] (K.proposition n.US.conclusion)))
        "a producer elim-unused node was already checked by another kernel";
      require (pending US.RewriteRule q r = 1) "an elim-unused equation was checked under the rewrite label";
      require (pending US.ElimUnused r q = 1) "a reversed elim-unused node was checked";
      if r <> R.true_expr then
        require (pending US.ElimUnused q R.true_expr = 1) "an elim-unused node with a used binder dropped was checked")
    (steps_d @ steps_h)

(* der (Z3_Quantifier_NnfReplay.der_step) at native scale, on the normal stack, on both Sorted paths. Quant-intro
   leaves under a Term binder: a source-order remainder (forall [Term] (or (not (= #1 #0)) (pt #0)
   (qt #0))) = (forall [Term] (or (pt #1) (qt #1))), the captured ForwardJumpLabel q3 node 477
   shapes in the producer's flatten_or order (the last literal first: (forall [Term] (or (not
   (= #1 #0)) (pt #0) (forall [Term] (rt #1 #0)))) = (forall [Term] (or (forall [Term] (rt #2 #0))
   (pt #1))), also with x on the left and t closed), a closed one-literal remainder, a definition
   lifted under a nested binder and a 4,000-deep remaining literal replay; 4,096-literal
   disjunctions are accepted in both orders, 4,097 literals and a 200,000-deep literal are refused
   by the admissions; a wrong substitution, an unlifted definition, a kept disequality, a dropped
   binder, a definition that mentions its variable and the reversed orientation are pending, and in
   the flatten_or order a different operand, a missing or duplicated literal, `and` for `or`, a
   negated literal, an unlifted definition and a definition captured by the nested binder are
   pending. The producer's own closed der steps (der.cpp on (forall x y. (or (not (= x 5)) (p x))),
   (... (or (not (= x 5)) (p x) (q x))) and (... (or (p x) (not (= x 5)) (q x) (r x)))) are checked
   as premise-free DestructiveEquality nodes by Z3_Proof_Checker.der_rewrite and by no other kernel;
   the 3- and 4-literal ones are in the flatten_or order, which the source-order reading refuses;
   under the RewriteRule label or with a wrong target the node stays open. *)
let sorted_der () =
  let module NR = Z3_Quantifier_NnfReplay in
  let module R = Z3_Proof_Clause in
  let module K = Z3_Proof_Checker in
  let term = A.BaseSort "Term" in
  let forall_ bs body = A.Quantifier (A.Forall_k, bs, A.bool_sort, body) in
  let exists_ bs body = A.Quantifier (A.Exists_k, bs, A.bool_sort, body) in
  let decl name domain range = { A.decl_name = name; domain; range; interp = None; int_params = [] } in
  let pt x = A.App (decl "pt" [term] A.bool_sort, [x]) and qt x = A.App (decl "qt" [term] A.bool_sort, [x]) in
  let rt x y = A.App (decl "rt" [term; term] A.bool_sort, [x; y]) in
  let c = A.App (decl "c" [] term, []) and d = A.App (decl "d" [] term, []) in
  let mk_or args = A.App ({ A.decl_name = "or"; domain = List.map (fun _ -> A.bool_sort) args; range = A.bool_sort;
                            interp = Some Z3_Ast_Tags.op_or; int_params = [] }, args) in
  let neq a b = R.mk_not_expr (R.mk_eq_expr a b) in
  let v n = A.Var (Z.of_int n, term) in
  let entry name formula premises sorts =
    { US.binder_name = name; binder_formula = formula; binder_premises = List.map Z.of_int premises;
      binder_sorts = sorts } in
  let padding n = List.init n (fun _ -> entry "refl" (R.mk_eq_expr R.true_expr R.true_expr) [] None) in
  let leaf q e pad =
    let inner x = mk_or [pt (v 0); x] in
    NR.replay [] { US.binder_entries = entry "der" (R.mk_eq_expr q e) [] None ::
                                      entry "monotonicity" (R.mk_eq_expr (inner q) (inner e)) [0] None ::
                                      entry "quant-intro" (R.mk_eq_expr (forall_ [term] (inner q)) (forall_ [term] (inner e)))
                                        [1] (Some [term]) :: padding pad;
                   binder_root = Z.of_int 2 } (US.Equal (forall_ [term] (inner q), forall_ [term] (inner e))) in
  let f = decl "f" [term] term in
  let rec applied depth acc = if depth = 0 then acc else applied (depth - 1) (A.App (f, [acc])) in
  let fc = A.App (f, [c]) in
  let flat_order xs = match List.rev xs with [] -> [] | l :: rest -> l :: List.rev rest in
  List.iter (fun (q, e, pad, name) ->
      require (NR.der_step q e && leaf q e pad = NR.Replayed) ("a der leaf was not replayed: " ^ name))
    [forall_ [term] (mk_or [neq (v 1) (v 0); pt (v 0); qt (v 0)]), forall_ [term] (mk_or [pt (v 1); qt (v 1)]), 0, "source order";
     forall_ [term] (mk_or [neq (v 1) (v 0); pt (v 0); forall_ [term] (rt (v 1) (v 0))]),
     forall_ [term] (mk_or [forall_ [term] (rt (v 2) (v 0)); pt (v 1)]), 0, "captured flatten_or order (node 477 e77, e98)";
     forall_ [term] (mk_or [neq (v 0) fc; pt (v 0); forall_ [term] (rt (v 1) (v 0))]),
     forall_ [term] (mk_or [forall_ [term] (rt fc (v 0)); pt fc]), 0, "captured flatten_or order (node 477 e187)";
     forall_ [term] (mk_or [neq (v 0) c; pt (v 0)]), forall_ [term] (pt c), 0, "one literal left";
     forall_ [term] (mk_or [neq (v 0) (v 1); exists_ [term] (rt (v 1) (v 0))]),
     forall_ [term] (exists_ [term] (rt (v 2) (v 0))), 0, "lifted under a binder";
     forall_ [term] (mk_or [neq (v 0) c; pt (applied 4000 (v 0))]), forall_ [term] (pt (applied 4000 c)), 200, "4,000-deep literal"];
  let wide n = List.init n (fun k -> A.App (decl ("w" ^ string_of_int k) [term] A.bool_sort, [v 0])) in
  let subst_wide n = List.init n (fun k -> A.App (decl ("w" ^ string_of_int k) [term] A.bool_sort, [c])) in
  require (NR.der_step (forall_ [term] (mk_or (neq (v 0) c :: wide 4095))) (forall_ [term] (mk_or (subst_wide 4095))))
    "a 4,096-literal der step was refused";
  require (NR.der_step (forall_ [term] (mk_or (neq (v 0) c :: wide 4095)))
             (forall_ [term] (mk_or (flat_order (subst_wide 4095)))))
    "a 4,096-literal der step in the flatten_or order was refused";
  require (not (NR.der_step (forall_ [term] (mk_or (neq (v 0) c :: wide 4096))) (forall_ [term] (mk_or (subst_wide 4096)))))
    "a 4,097-literal der step was accepted";
  require (not (NR.der_step (forall_ [term] (mk_or (neq (v 0) c :: wide 4096)))
                  (forall_ [term] (mk_or (flat_order (subst_wide 4096))))))
    "a 4,097-literal der step in the flatten_or order was accepted";
  require (not (NR.der_step (forall_ [term] (mk_or [neq (v 0) c; pt (applied 200000 (v 0))]))
                  (forall_ [term] (pt (applied 200000 c)))))
    "a der step beyond the depth admission was accepted";
  let mk_and args = A.App ({ A.decl_name = "and"; domain = List.map (fun _ -> A.bool_sort) args; range = A.bool_sort;
                             interp = Some Z3_Ast_Tags.op_and; int_params = [] }, args) in
  let flat_q = forall_ [term] (mk_or [neq (v 0) c; pt (v 0); qt (v 0)]) in
  let nested_q = forall_ [term] (mk_or [neq (v 1) (v 0); pt (v 0); forall_ [term] (rt (v 1) (v 0))]) in
  List.iter (fun (q, e, name) ->
      require (not (NR.der_step q e)) ("a der mutant was accepted: " ^ name);
      require (leaf q e 0 = NR.Unreplayed) ("a der mutant was replayed: " ^ name))
    [forall_ [term] (mk_or [neq (v 0) c; pt (v 0)]), forall_ [term] (pt d), "wrong substitution";
     forall_ [term] (mk_or [neq (v 0) (v 1); exists_ [term] (rt (v 1) (v 0))]),
     forall_ [term] (exists_ [term] (rt (v 1) (v 0))), "definition not lifted";
     forall_ [term] (mk_or [neq (v 0) c; pt (v 0)]), forall_ [term] (mk_or [neq c c; pt c]), "disequality kept";
     forall_ [term] (mk_or [neq (v 0) c; pt (v 0)]), pt c, "binder dropped";
     forall_ [term] (mk_or [neq (v 0) (A.App (f, [v 0])); pt (v 0)]), forall_ [term] (pt (A.App (f, [v 0]))), "x in t";
     forall_ [term] (pt c), forall_ [term] (mk_or [neq (v 0) c; pt (v 0)]), "reversed orientation";
     flat_q, forall_ [term] (mk_or [qt c; pt d]), "flatten_or order: different operand";
     flat_q, forall_ [term] (qt c), "flatten_or order: missing literal";
     flat_q, forall_ [term] (mk_or [qt c; qt c]), "flatten_or order: duplicated literal";
     flat_q, forall_ [term] (mk_and [qt c; pt c]), "flatten_or order: and for or";
     flat_q, forall_ [term] (mk_or [qt c; R.mk_not_expr (pt c)]), "flatten_or order: negated literal";
     nested_q, forall_ [term] (mk_or [forall_ [term] (rt (v 1) (v 0)); pt (v 1)]), "flatten_or order: not lifted";
     nested_q, forall_ [term] (mk_or [forall_ [term] (rt (v 0) (v 0)); pt (v 1)]), "flatten_or order: captured"];
  let node kind q r = { US.kind = kind; conclusion = US.Equal (q, r); premises = [] } in
  let produced text =
    let assertions, proof = unsat text in
    let doc, schema = B.marshal_with_datatypes assertions proof in
    let der_steps = List.filter_map (fun e -> match US.classify_fact e.PS.formula with
        | Some (US.Equal (q, r)) when e.PS.rule = US.DestructiveEquality -> Some (q, r)
        | _ -> None) doc.PS.entries in
    require (der_steps <> []) "no closed der step was produced";
    let pending kind q r = match K.check_node schema [] (node kind q r) with
      | Some (_, n) -> Z.to_int n
      | None -> failwith "a well-sorted der node was rejected" in
    List.iter (fun (q, r) ->
        require (K.der_rewrite (node US.DestructiveEquality q r) && pending US.DestructiveEquality q r = 0)
          "a producer der node was not checked";
        require (not (K.consequence schema [] (K.proposition (node US.DestructiveEquality q r).US.conclusion)))
          "a producer der node was already checked by another kernel";
        require (pending US.RewriteRule q r = 1) "a der equation was checked under the rewrite label";
        require (pending US.DestructiveEquality q R.true_expr = 1) "a der node with a wrong target was checked")
      der_steps;
    der_steps in
  ignore (produced "(declare-fun p (Int) Bool)(assert (forall ((x Int) (y Int)) (or (not (= x 5)) (p x))))(assert (not (p 5)))");
  List.iter (fun text ->
      List.iter (fun (q, r) -> match q, r with
          | A.Quantifier (_, bs, _, A.App (_, lits)), A.Quantifier (_, _, _, body') ->
            let n = Z.of_int (List.length bs) in
            require (List.length lits >= 3 && NR.der_order n (NR.flat_order lits) body' && not (NR.der_order n lits body'))
              "a producer der step was not in the flatten_or order"
          | _ -> failwith "a producer der step is not a quantified disjunction")
        (produced text))
    ["(declare-fun p (Int) Bool)(declare-fun q (Int) Bool)\
      (assert (forall ((x Int) (y Int)) (or (not (= x 5)) (p x) (q x))))(assert (not (p 5)))(assert (not (q 5)))";
     "(declare-fun p (Int) Bool)(declare-fun q (Int) Bool)(declare-fun r (Int) Bool)\
      (assert (forall ((x Int) (y Int)) (or (p x) (not (= x 5)) (q x) (r x))))\
      (assert (not (p 5)))(assert (not (q 5)))(assert (not (r 5)))"]

(* pull-quant (Z3_Quantifier_NnfReplay.pull_ok) at native scale, on the normal stack, in quant-intro certificates.
   Leaves under a Term binder: the captured ForwardJumpLabel shape (or A B (forall [Term] D)) =
   (forall [Term] (or A' B' D)) with the other children lifted, forall under `and`, exists under
   `or`, the nested forall flattened, a 4,000-deep child and 64 pulled binders replay; 65 binders
   and a 200,000-deep child are refused by the admissions; an unlifted child, two quantified
   children, a changed kind, the reversed orientation and an exists flatten are pending. *)
let sorted_pull_quant () =
  let module NR = Z3_Quantifier_NnfReplay in
  let module R = Z3_Proof_Clause in
  let term = A.BaseSort "Term" in
  let forall_ bs body = A.Quantifier (A.Forall_k, bs, A.bool_sort, body) in
  let exists_ bs body = A.Quantifier (A.Exists_k, bs, A.bool_sort, body) in
  let decl name domain range = { A.decl_name = name; domain; range; interp = None; int_params = [] } in
  let pt x = A.App (decl "pt" [term] A.bool_sort, [x]) and qt x = A.App (decl "qt" [term] A.bool_sort, [x]) in
  let rt x y = A.App (decl "rt" [term; term] A.bool_sort, [x; y]) in
  let nary name interp args = A.App ({ A.decl_name = name; domain = List.map (fun _ -> A.bool_sort) args;
                                       range = A.bool_sort; interp = Some interp; int_params = [] }, args) in
  let mk_or = nary "or" Z3_Ast_Tags.op_or and mk_and = nary "and" Z3_Ast_Tags.op_and in
  let v n = A.Var (Z.of_int n, term) in
  let entry name formula premises sorts =
    { US.binder_name = name; binder_formula = formula; binder_premises = List.map Z.of_int premises;
      binder_sorts = sorts } in
  let padding n = List.init n (fun _ -> entry "refl" (R.mk_eq_expr R.true_expr R.true_expr) [] None) in
  let leaf e q pad =
    let inner x = mk_or [pt (v 0); x] in
    NR.replay [] { US.binder_entries = entry "pull-quant" (R.mk_eq_expr e q) [] None ::
                                      entry "monotonicity" (R.mk_eq_expr (inner e) (inner q)) [0] None ::
                                      entry "quant-intro" (R.mk_eq_expr (forall_ [term] (inner e)) (forall_ [term] (inner q)))
                                        [1] (Some [term]) :: padding pad;
                   binder_root = Z.of_int 2 } (US.Equal (forall_ [term] (inner e), forall_ [term] (inner q))) in
  let f = decl "f" [term] term in
  let rec applied depth acc = if depth = 0 then acc else applied (depth - 1) (A.App (f, [acc])) in
  let terms k = List.init k (fun _ -> term) in
  List.iter (fun (e, q, pad, name) ->
      require (NR.pull_ok e q && leaf e q pad = NR.Replayed) ("a pull-quant leaf was not replayed: " ^ name))
    [mk_or [pt (v 0); qt (v 0); forall_ [term] (rt (v 1) (v 0))],
     forall_ [term] (mk_or [pt (v 1); qt (v 1); rt (v 1) (v 0)]), 0, "captured";
     mk_and [pt (v 0); forall_ [term] (rt (v 1) (v 0))], forall_ [term] (mk_and [pt (v 1); rt (v 1) (v 0)]), 0, "forall under and";
     mk_or [exists_ [term] (rt (v 1) (v 0)); pt (v 0)], exists_ [term] (mk_or [rt (v 1) (v 0); pt (v 1)]), 0, "exists under or";
     forall_ [term] (forall_ [term] (rt (v 2) (v 0))), forall_ [term; term] (rt (v 2) (v 0)), 0, "flatten";
     mk_or [pt (applied 4000 (v 0)); forall_ [term] (rt (v 1) (v 0))],
     forall_ [term] (mk_or [pt (applied 4000 (v 1)); rt (v 1) (v 0)]), 200, "4,000-deep child";
     mk_or [pt (v 0); forall_ (terms 64) (pt (v 64))], forall_ (terms 64) (mk_or [pt (v 64); pt (v 64)]), 0, "64 binders"];
  require (not (NR.pull_ok (mk_or [pt (v 0); forall_ (terms 65) (pt (v 65))]) (forall_ (terms 65) (mk_or [pt (v 65); pt (v 65)]))))
    "a pull-quant step over 65 binders was accepted";
  require (not (NR.pull_ok (mk_or [pt (applied 200000 (v 0)); forall_ [term] (rt (v 1) (v 0))])
                  (forall_ [term] (mk_or [pt (applied 200000 (v 1)); rt (v 1) (v 0)]))))
    "a pull-quant step beyond the depth admission was accepted";
  List.iter (fun (e, q, name) ->
      require (not (NR.pull_ok e q)) ("a pull-quant mutant was accepted: " ^ name);
      require (leaf e q 0 = NR.Unreplayed) ("a pull-quant mutant was replayed: " ^ name))
    [mk_or [pt (v 0); forall_ [term] (rt (v 1) (v 0))], forall_ [term] (mk_or [pt (v 0); rt (v 1) (v 0)]), "not lifted";
     mk_or [forall_ [term] (pt (v 0)); forall_ [term] (qt (v 0))], forall_ [term] (mk_or [pt (v 0); qt (v 0)]), "two quantified children";
     mk_or [pt (v 0); forall_ [term] (rt (v 1) (v 0))], exists_ [term] (mk_or [pt (v 1); rt (v 1) (v 0)]), "kind changed";
     forall_ [term] (mk_or [pt (v 1); rt (v 1) (v 0)]), mk_or [pt (v 0); forall_ [term] (rt (v 1) (v 0))], "reversed orientation";
     exists_ [term] (exists_ [term] (rt (v 2) (v 0))), exists_ [term; term] (rt (v 2) (v 0)), "exists flatten"]

(* The base-sort name charge of the scope guard (Z3_Proof_BinderScope.sort_tasks_within) counts two
   equal names once and doubles the count (Z3_Proof_BinderScope.name_pair_units): a cost reduction
   only. For every pair below the units equal the previous charge name_length a + name_length b,
   and the comparison of BaseSort a with BaseSort b returns the previous result and work left
   with exactly enough work, one unit short (exhausted) and spare work. The pairs: equal names
   (built separately, so the count-once branch rests on string equality, not identity), a
   prefix, equal lengths that differ, empty names, 300,000-character names (equal, and differing
   in the last character), valid non-ASCII UTF-8, and malformed bytes (a lone continuation byte,
   a truncated lead byte, U+FFFD itself against a byte the decoder reads as U+FFFD). *)
let name_pair_units_equivalence () =
  let huge c = String.make 300000 'S' ^ String.make 1 c in
  let pairs = [
    "Term", "Te" ^ "rm"; "Term", "Term2"; "Term2", "Term"; "abc", "abd"; "", ""; "", "x";
    huge 'S', huge 'S'; huge 'S', huge 'T';
    "\xc3\xa9\xe5\x90\x8d", "\xc3\xa9" ^ "\xe5\x90\x8d"; "\xc3\xa9\xe5\x90\x8d", "\xc3\xa9\xe5\x90\x8e";
    "\x80\xc3", "\x80" ^ "\xc3"; "\xc3", "\xc3\xa9"; "\xef\xbf\xbd", "\x80" ] in
  List.iter (fun (a, b) ->
      let previous = Z.add (BS.name_length a) (BS.name_length b) in
      require (Z.equal (BS.name_pair_units a b) previous) "name pair units differ from both names' lengths";
      let units = Z.succ previous in
      List.iter (fun w ->
          let expected = if Z.lt w units then None else Some (a = b, Z.sub w units) in
          require (BS.sort_eq_within w (A.BaseSort a) (A.BaseSort b) = expected)
            "the base-sort comparison changed its result or work left")
        [Z.pred units; units; Z.add units (Z.of_int 7)])
    pairs

let sorted_epsilon_skolemization () =
  let module K = Z3_Proof_Checker in
  let module E = Z3_Quantifier_SkolemSoundness in
  let module R = Z3_Proof_Clause in
  let declarations =
    "(declare-datatype T ((C (field Int))))\
     (declare-fun p (Int Int) Bool)(declare-fun q (T Int) Bool)\
     (declare-const c Int)(declare-const h Int)(declare-const t T)\
     (declare-fun k (Int) Int)" in
  let fixture left right =
    let c = context () in
    let native = parse c (declarations ^ "(assert (= " ^ left ^ " " ^ right ^ "))") in
    let st = B.marshal_expressions (B.empty_state ()) native in
    let schema = N.view_datatypes st.B.retained_sorts in
    let a, b = match B.cached_expression st (List.hd native) with
      | A.App (_, [a; b]) -> a, b
      | _ -> failwith "expected a Skolem test equation" in
    let entry = { PS.rule = US.Skolemization;
      formula = Z3_Proof_Observation_Syntax.mk_oeq_expr a b; premise_ids = [] } in
    let doc = { PS.declarations = []; expressions = [a; b]; assertions = [R.false_expr];
      entries = [entry; { PS.rule = US.Asserted; formula = R.false_expr; premise_ids = [] }];
      root = Z.one } in
    schema, doc, entry, a, b in
  let cases = [
    "(exists ((x Int)) (p x x))", "(p c c)", true;
    "(not (forall ((x Int)) (p x x)))", "(not (p c c))", true;
    "(not (forall ((x Int)) (not (p x x))))", "(p c c)", true;
    "(exists ((x T) (y Int)) (q x y))", "(q t c)", true;
    "(exists ((x Int) (y Int)) (not (= x y)))", "(not (= c h))", true;
    "(exists ((x Int) (unused T)) (p x x))", "(p c c)", true;
    "(exists ((x Int)) (forall ((y Int)) (p x y)))",
      "(forall ((y Int)) (p c y))", true;
    "(exists ((x Int)) (p x x))", "(p c h)", false;
    "(exists ((x Int) (y Int)) (not (= x y)))", "(not (= c c))", false;
    "(exists ((x Int)) (p x c))", "(p c c)", false;
    "(forall ((x Int)) (p x x))", "(p c c)", false;
    "(not (forall ((x Int)) (p x x)))", "(p c c)", false;
    "(exists ((x Int)) (p x h))", "(p (k h) h)", false;
  ] in
  List.iter (fun (left, right, expected) ->
    let schema, doc, entry, a, b = fixture left right in
    let ds = K.epsilon_context schema doc in
    require (K.epsilon_entry schema ds entry = expected)
      ("incorrect typed epsilon eligibility: " ^ left ^ " -> " ^ right);
    let result, diagnostic = K.check_document_epsilon_diagnosed schema doc in
    require (result = K.check_document_epsilon schema doc &&
             diagnostic = K.diagnose_document_epsilon schema doc)
      "typed epsilon checking and diagnostics disagree";
    if expected then (
      require (K.check_document schema doc = Some Z.one && result = Some Z.zero)
        "typed epsilon did not discharge precisely the isolated Skolem obligation";
      require (K.epsilon_context schema
        { doc with PS.assertions = R.mk_eq_expr b b :: doc.PS.assertions } = [])
        "typed epsilon reused a witness already present in original inputs";
      require (not (K.epsilon_entry schema ds { entry with PS.premise_ids = [Z.zero] }))
        "typed epsilon ignored an unexpected premise";
      require (not (K.epsilon_entry schema ds { entry with PS.formula = R.mk_eq_expr a b }))
        "typed epsilon admitted an ordinary equality lookalike";
      let conflicting = List.hd ds in
      require (not (E.eligible schema
        { conflicting with Z3_Quantifier_Skolem.dependencies = [Z.zero, (A.SortApp (A.IntSymbol, []))] }))
        "typed epsilon admitted a dependency-bearing certificate"))
    cases;
  let schema, doc, _, a, b = fixture
    "(exists ((x Int)) (p x x))" "(p c c)" in
  let module NR = Z3_Quantifier_NnfReplay in
  let padded negative count target =
    let bound, body = match a with
      | A.Quantifier (A.Exists_k, bound, _, body) -> bound, body
      | _ -> failwith "expected an existential block" in
    let extend e =
      let args = e :: List.init count (fun _ -> R.true_expr) in
      A.App (R.and_decl args, args) in
    let left = A.Quantifier
      ((if negative then A.Forall_k else A.Exists_k), bound, A.bool_sort, extend body) in
    if negative then R.mk_not_expr left, R.mk_not_expr (extend target)
    else left, extend target in
  let certificate negative left right =
    let inner = { US.binder_name = "sk";
      binder_formula = Z3_Proof_Observation_Syntax.mk_oeq_expr left right;
      binder_premises = []; binder_sorts = None } in
    let root_left = if negative then left else R.mk_not_expr (R.mk_not_expr left) in
    let root = { US.binder_name = (if negative then "nnf-pos" else "nnf-neg");
      binder_formula = Z3_Proof_Observation_Syntax.mk_oeq_expr root_left right;
      binder_premises = [Z.zero]; binder_sorts = None } in
    let cert = { US.binder_entries = [inner; root]; binder_root = Z.one } in
    let entry = { PS.rule = US.QuantifierIntroduction cert;
      formula = root.US.binder_formula; premise_ids = [] } in
    inner, cert, { doc with PS.entries = entry :: List.tl doc.PS.entries } in
  List.iter (fun negative ->
    let count = if negative then 4090 else 4091 in
    let left, right = padded negative count b in
    let inner, cert, large_doc = certificate negative left right in
    require (A.expression_budget (Z.of_int 4096) left = Some Z.zero &&
             A.expression_budget (Z.of_int 4096) right <> None &&
             A.expression_budget (Z.of_int 4096) inner.US.binder_formula = None)
      "inner Skolem operand-budget fixture missed its boundary";
    let ds = K.epsilon_context schema large_doc in
    require (K.inner_entry schema ds inner &&
             NR.replay large_doc.PS.assertions cert
               (Option.get (US.classify_fact (List.hd large_doc.PS.entries).PS.formula)) = NR.Unreplayed &&
             K.check_document_epsilon schema large_doc = Some Z.zero)
      "bounded inner Skolem choice did not discharge its NNF certificate";
    let over_left, over_right = padded negative (count + 1) b in
    let over, _, over_doc = certificate negative over_left over_right in
    require (K.inner_definition schema over = None &&
             K.check_document_epsilon schema over_doc = Some Z.one)
      "oversized inner Skolem source was admitted";
    let malformed_target = match b with
      | A.App (f, [x; _]) ->
        let other = match x with
          | A.App (g, []) -> A.App ({ g with A.decl_name = g.A.decl_name ^ ":other" }, [])
          | _ -> failwith "expected a witness constant" in
        A.App (f, [x; other])
      | _ -> failwith "expected a binary predicate" in
    let bad_left, bad_right = padded negative count malformed_target in
    let malformed, _, malformed_doc = certificate negative bad_left bad_right in
    require (K.inner_definition schema malformed = None &&
             K.check_document_epsilon schema malformed_doc = Some Z.one)
      "inconsistent inner Skolem witnesses were admitted";
    require (K.inner_definition schema { inner with US.binder_premises = [Z.zero] } = None &&
             K.inner_definition schema { inner with US.binder_sorts = Some [] } = None &&
             K.inner_definition schema { inner with US.binder_formula = R.mk_eq_expr left right } = None)
      "inner Skolem certificate bypassed its shape gates";
    require (K.epsilon_context schema
      { large_doc with PS.assertions = right :: large_doc.PS.assertions } = [])
      "inner Skolem witness occurred in original assertions";
    let future = { cert with US.binder_entries =
      { inner with US.binder_premises = [Z.one] } :: List.tl cert.US.binder_entries } in
    let first = List.hd large_doc.PS.entries in
    require (K.check_document_epsilon schema
      { large_doc with PS.entries = { first with PS.rule = US.QuantifierIntroduction future } ::
                                   List.tl large_doc.PS.entries } = None)
      "malformed inner NNF certificate was not rejected")
    [false; true];
  let schema, doc, entry, _, _ = fixture
    "(exists ((x Int)) (p x x))" "(p c c)" in
  let _, _, conflict, _, _ = fixture
    "(exists ((x Int)) (not (p x x)))" "(not (p c c))" in
  require (K.epsilon_context schema { doc with PS.entries = entry :: conflict :: doc.PS.entries } = [])
    "incompatible typed choice equations shared a witness";
  require (List.length (K.epsilon_context schema { doc with PS.entries = entry :: doc.PS.entries }) = 1)
    "duplicate identical typed choice equations were rejected";
  let schema, doc, first, _, _ = fixture "(exists ((x Int)) (= x h))" "(= c h)" in
  let _, _, second, _, _ = fixture "(exists ((x Int)) (= x c))" "(= h c)" in
  require (K.epsilon_context schema { doc with PS.entries = [first; second] } = [])
    "cyclic typed choice equations were admitted";
  List.iter (fun source ->
    let assertions, proof = unsat source in
    let doc, schema = B.marshal_with_datatypes assertions proof in
    require (schema.Z3_Datatype_Signature.cases <> []) "native epsilon test omitted datatypes";
    require (K.epsilon_context schema doc <> []) "native epsilon test omitted a closed choice block";
    let before, after = K.diagnose_document schema doc, K.diagnose_document_epsilon schema doc in
    match before, after with
    | PS.DocumentChecked (old_pending, old_unmet), PS.DocumentChecked (pending, unmet) ->
      let sk = List.fold_left (fun n obligation ->
        if obligation.PS.obligation_rule = US.Skolemization
        then Z.add n obligation.PS.obligation_count else n) Z.zero old_unmet in
      require (Z.sign sk > 0 && Z.equal (Z.add pending sk) old_pending &&
               List.for_all (fun obligation -> obligation.PS.obligation_rule <> US.Skolemization) unmet)
        ("native typed epsilon did not discharge its Skolem steps: " ^ source)
    | _ -> failwith "native typed epsilon rejected a previously checkable proof")
    [
      "(declare-datatype T ((C (field Int))))(declare-fun p (T) Bool)\
       (assert (exists ((x T)) (p x)))(assert (forall ((x T)) (not (p x))))";
      "(declare-datatype T ((C (field Int))))(declare-fun p (T) Bool)(declare-fun q (T) Bool)\
       (assert (not (forall ((x T)) (p x))))(assert (forall ((x T)) (q x)))\
       (assert (forall ((x T)) (=> (q x) (p x))))";
    ];
  let assertions, proof = unsat
    "(declare-fun p (Int) Bool)(assert (exists ((x Int)) (p x)))\
     (assert (forall ((x Int)) (not (p x))))" in
  let doc, schema = B.marshal_with_datatypes assertions proof in
  require (K.epsilon_context schema doc <> [] &&
           K.check_document_epsilon schema doc = Some Z.zero)
    "native typed integer epsilon refutation was not fully certified"

(* Readable output on the epsilon route. The elaborated document keeps one entry per ORIGINAL entry (a used Skolem step only
   changes its rule label to Asserted, and every choice equation is appended to the assertions), so an obligation or a
   rejected entry names the same original entry and premise ids; an assertion-stage rejection carries no index at all. The
   report is rendered from the one diagnosed check, which equals the plain epsilon check. *)
let readable_epsilon_provenance () =
  let module K = Z3_Proof_Checker in
  let module R = Z3_Native_Cli.Readable in
  let module RT = Z3_Proof_Clause in
  let contains text needle =
    let n = String.length needle in
    let rec from i = i + n <= String.length text && (String.sub text i n = needle || from (i + 1)) in
    from 0 in
  let c = context () in
  let native = parse c
    "(declare-fun p (Int Int) Bool)(declare-const c Int)\
     (assert (= (exists ((x Int)) (p x x)) (p c c)))" in
  let st = B.marshal_expressions (B.empty_state ()) native in
  let schema = N.view_datatypes st.B.retained_sorts in
  let a, b = match B.cached_expression st (List.hd native) with
    | A.App (_, [a; b]) -> a, b
    | _ -> failwith "expected a Skolem test equation" in
  let skolem = { PS.rule = US.Skolemization; formula = Z3_Proof_Observation_Syntax.mk_oeq_expr a b; premise_ids = [] } in
  let document entries = { PS.declarations = []; expressions = [a; b]; assertions = [RT.false_expr];
                           entries; root = Z.one } in
  let diagnosed doc =
    let result, diagnostic = K.check_document_epsilon_diagnosed schema doc in
    require (result = K.check_document_epsilon schema doc && diagnostic = K.diagnose_document_epsilon schema doc)
      "epsilon check and diagnosis disagree";
    result, diagnostic, R.report_text 1 (Z3_Native_Cli.result_text result) doc diagnostic in
  (* an open step after the used Skolem step: its obligation names original entry 1 and its premise #0 *)
  let doc = document [skolem; { PS.rule = US.Unverified "open-step"; formula = RT.false_expr; premise_ids = [Z.zero] }] in
  require (K.epsilon_context schema doc <> []) "the provenance fixture lost its choice block";
  let result, diagnostic, text = diagnosed doc in
  (match diagnostic with
   | PS.DocumentChecked (pending, [obligation]) ->
       require (result = Some Z.one && Z.equal pending Z.one && Z.equal obligation.PS.obligation_index Z.one &&
                obligation.PS.obligation_rule = US.Unverified "open-step")
         "the epsilon obligation does not name its original entry"
   | _ -> failwith "expected exactly one open step after epsilon elaboration");
  require (contains text "\tnode=1\t" && contains text "  node 1: premises: #0\n")
    "readable epsilon output lost the original node or premise ids";
  require (not (contains text "no source-node mapping")) "readable epsilon output dropped a valid source mapping";
  (* an ill-scoped entry after the used Skolem step is rejected at its own original index *)
  let doc = document [skolem; { PS.rule = US.Unverified "bad"; formula = A.Var (Z.zero, A.bool_sort); premise_ids = [] }] in
  let result, diagnostic, text = diagnosed doc in
  (match diagnostic with
   | PS.DocumentRejected (PS.ProofEntry, Some index, _) ->
       require (result = None && Z.equal index Z.one) "the epsilon rejection does not name its original entry"
   | _ -> failwith "expected a proof-entry rejection after epsilon elaboration");
  require (contains text "  node 1: rule=bad premises: none\n") "readable epsilon rejection lost its original entry";
  (* a rejected original assertion is reported without any index (never an appended choice equation's) *)
  let doc = { (document [skolem; { PS.rule = US.Asserted; formula = RT.false_expr; premise_ids = [] }])
              with PS.assertions = [A.Var (Z.zero, A.bool_sort)] } in
  let result, diagnostic, text = diagnosed doc in
  require (result = None && diagnostic = PS.DocumentRejected (PS.OriginalAssertions, None, None))
    "an epsilon assertion-stage rejection carried an index";
  require (contains text "\tstage=original-assertions\tindex=-\n" && not (contains text "  node "))
    "readable epsilon assertion rejection attached a node"

let sorted_quantifier_rewrites () =
  let module K = Z3_Proof_Checker in
  let module S = Z3_Datatype_Signature in
  let c = context () in
  let declarations =
    "(declare-datatype T ((C (field Int)) (D)))\
     (declare-fun P (T) Bool)(declare-fun Q (T Int) Bool)\
     (declare-fun box (Bool) T)\
     (declare-fun mix (Int Bool) T)\
     (declare-fun fakeEq (Int Int) Bool)\
     (declare-fun fakeAdd (Int Int) Int)\
     (declare-fun fakeIte (Bool T T) T)\
     (declare-fun fake (Bool Bool) Bool)" in
  let check expected left right =
    let native = List.hd (parse c
      (declarations ^ "(assert (= " ^ left ^ " " ^ right ^ "))")) in
    let st = B.marshal_expressions (B.empty_state ()) [native] in
    let schema = N.view_datatypes st.B.retained_sorts in
    require (S.valid schema && schema.S.cases <> [])
      "sorted quantifier regression did not retain its datatype signature";
    let formula = B.cached_expression st native in
    let conclusion = Option.get (US.classify_fact formula) in
    List.iter (fun kind ->
      let result = K.check_node schema []
        { US.kind; conclusion = conclusion; premises = [] } in
      let checked = match result with
        | Some (_, pending) -> Z.equal pending Z.zero
        | None -> failwith "sorted quantifier checker rejected a well-sorted equality" in
      require (checked = expected)
        ("unexpected sorted quantifier rewrite: " ^ left ^ " -> " ^ right))
      [US.RewriteRule; US.QuantifierIntroduction {
        US.binder_entries = []; binder_root = Z.minus_one }];
    (match formula with
     | A.App (f, args) ->
         require (not (K.consequence schema [] (A.App ({ f with A.interp = None }, args))))
           "an uninterpreted equality lookalike justified a quantifier rewrite"
     | _ -> failwith "expected a quantified equality")
  in
  check true
    "(forall ((x T) (y Int)) (=> (P x) (Q x y)))"
    "(forall ((x T) (y Int)) (or (Q x y) (not (P x))))";
  check true
    "(exists ((x T)) (not (and (P x) (Q x 0))))"
    "(exists ((x T)) (or (not (P x)) (not (Q x 0))))";
  check true
    "(lambda ((x T)) (=> (P x) (Q x 0)))"
    "(lambda ((x T)) (or (not (P x)) (Q x 0)))";
  check true
    "(forall ((x T)) (= (box (and (P x) (Q x 0))) x))"
    "(forall ((x T)) (= (box (not (or (not (P x)) (not (Q x 0))))) x))";
  check true
    "(forall ((x T)) (exists ((y Int)) (= (box (and (P x) (Q x y))) x)))"
    "(forall ((x T)) (exists ((y Int)) (= (box (not (or (not (P x)) (not (Q x y))))) x)))";
  check true
    "(lambda ((x T)) (box (and (P x) (Q x 0))))"
    "(lambda ((x T)) (box (not (or (not (P x)) (not (Q x 0))))))";
  check true
    "(forall ((x T)) (exists ((y Int)) (= 346 (field x))))"
    "(forall ((x T)) (exists ((y Int)) (= (field x) 346)))";
  check true
    "(forall ((x T) (y Real)) (= 1.0 y))"
    "(forall ((x T) (y Real)) (= y 1.0))";
  check true
    "(forall ((x T)) (=> (P x) (forall ((y Int)) (= 7 (field x)))))"
    "(forall ((x T)) (or (forall ((y Int)) (= (field x) 7)) (not (P x))))";
  check true
    "(forall ((x T)) (not (and (P x) (exists ((y Int)) (= 7 (field x))))))"
    "(forall ((x T)) (or (not (P x)) (not (exists ((y Int)) (= (field x) 7)))))";
  check true
    "(forall ((x T)) (= (P x) (forall ((y Int)) (= 7 (field x)))))"
    "(forall ((x T)) (= (forall ((y Int)) (= (field x) 7)) (P x)))";
  check false
    "(forall ((x T)) (=> (P x) (forall ((y Int)) (=> (Q x y) (forall ((z Int)) (= 7 (field x)))))))"
    "(forall ((x T)) (or (forall ((y Int)) (or (forall ((z Int)) (= (field x) 7)) (not (Q x y)))) (not (P x))))";
  let rec duplicate depth body =
    if depth = 0 then body
    else duplicate (depth - 1) ("(let ((p " ^ body ^ ")) (and p p))")
  in
  let large_body = duplicate 8 "(forall ((y Int)) (= 7 (field x)))" in
  check false
    ("(forall ((x T)) " ^ large_body ^ ")")
    "(forall ((x T)) (forall ((y Int)) (= (field x) 7)))";
  check true
    ("(forall ((x T)) (=> (P x) " ^ large_body ^ "))")
    ("(forall ((x T)) (or (not (P x)) " ^ large_body ^ "))");
  check false
    "(forall ((x T)) (= (P x) (forall ((y Int)) (= 7 (field x)))))"
    "(forall ((x T)) (= (forall ((y Int)) (= (field x) 8)) (P x)))";
  check true
    "(lambda ((x T)) (ite (P x) x D))"
    "(lambda ((x T)) (ite (not (P x)) D x))";
  check true
    "(lambda ((x T)) (ite (and (P x) (Q x 0)) x D))"
    "(lambda ((x T)) (ite (or (not (P x)) (not (Q x 0))) D x))";
  check false
    "(forall ((x T)) (= 346 (field x)))"
    "(forall ((x T)) (= (field x) 347))";
  check false
    "(forall ((x T)) (=> (P x) (forall ((y Int)) (= 7 (field x)))))"
    "(forall ((x T)) (or (forall ((y Int)) (= (field x) 8)) (not (P x))))";
  check false
    "(lambda ((x T)) (ite (P x) x D))"
    "(lambda ((x T)) (ite (not (P x)) x D))";
  check false
    "(lambda ((x T)) (ite (P x) x D))"
    "(lambda ((x T)) (ite (not (Q x 0)) D x))";
  check false
    "(forall ((x T)) (fakeEq 346 (field x)))"
    "(forall ((x T)) (fakeEq (field x) 346))";
  check false
    "(lambda ((x T)) (fakeIte (P x) x D))"
    "(lambda ((x T)) (fakeIte (not (P x)) D x))";
  check true
    "(forall ((x T)) (= (+ (field x) 0) 7))"
    "(forall ((x T)) (= (field x) 7))";
  check true
    "(lambda ((x T)) (+ (field x) 0))"
    "(lambda ((x T)) (field x))";
  check true
    "(forall ((x T) (y Int)) (= (+ (field x) y) 7))"
    "(forall ((x T) (y Int)) (= (+ y (field x)) 7))";
  check true
    "(forall ((x T) (y Int)) (>= (field x) y))"
    "(forall ((x T) (y Int)) (>= (+ (field x) (* (- 1) y)) 0))";
  check true
    "(forall ((x T) (y Int)) (not (> (+ (field x) 3) y)))"
    "(forall ((x T) (y Int)) (<= (+ (field x) (* (- 1) y)) (- 3)))";
  check true
    "(forall ((x T) (y Int)) (= (* 2 (- (field x) y)) 0))"
    "(forall ((x T) (y Int)) (= (field x) y))";
  check false
    "(forall ((x T) (y Int)) (>= (field x) y))"
    "(forall ((x T) (y Int)) (>= (+ (field x) (* (- 1) y)) 1))";
  check false
    "(forall ((x T) (y Int)) (>= (field x) y))"
    "(forall ((x T) (y Int)) (> (field x) y))";
  check false
    "(lambda ((x T)) (fakeAdd (field x) 0))"
    "(lambda ((x T)) (field x))";
  check false
    "(forall ((x T) (y Real)) (= (+ y 0.0) 7.0))"
    "(forall ((x T) (y Real)) (= y 7.0))";
  check false
    ("(lambda ((x T)) (+ (field x) " ^
      String.concat " " (List.init 256 (fun _ -> "0")) ^ "))")
    "(lambda ((x T)) (field x))";
  let clauses = List.init 30 (fun i ->
    Printf.sprintf "(or (Q x %d) (Q x %d))" (2 * i) (2 * i + 1)) in
  let conjunction xs = "(and " ^ String.concat " " xs ^ ")" in
  check true
    ("(forall ((x T)) " ^ conjunction clauses ^ ")")
    ("(forall ((x T)) " ^ conjunction (List.rev clauses) ^ ")");
  check true
    ("(lambda ((x T)) (mix (+ (field x) 0) " ^ conjunction clauses ^ "))")
    ("(lambda ((x T)) (mix (field x) " ^ conjunction (List.rev clauses) ^ "))");
  check false
    "(forall ((x T)) (= (box (and (P x) (Q x 0))) x))"
    "(forall ((x T)) (= (box (or (P x) (Q x 0))) x))";
  check false "(forall ((x T)) (P x))" "(forall ((x T)) (not (P x)))";
  check false "(forall ((x T)) (P x))" "(exists ((x T)) (P x))";
  check false "(forall ((x T) (y T)) (P x))" "(forall ((x T) (y T)) (P y))";
  check false
    "(forall ((x T)) (fake (P x) (Q x 0)))"
    "(forall ((x T)) (or (not (P x)) (Q x 0)))"

let sorted_constant_folding () =
  let module K = Z3_Proof_Checker in
  let c = context () in
  let declarations =
    "(declare-datatype T ((C (field Int))))\
     (declare-fun box (Bool) T)(declare-fun mix (Int Bool) T)\
     (declare-fun fakeEq (Int Int) Bool)(declare-fun fakeAdd (Int Int) Int)" in
  List.iter (fun (left, right, expected) ->
    let native = List.hd (parse c
      (declarations ^ "(assert (= " ^ left ^ " " ^ right ^ "))")) in
    let st = B.marshal_expressions (B.empty_state ()) [native] in
    let schema = N.view_datatypes st.B.retained_sorts in
    require (schema.Z3_Datatype_Signature.cases <> [])
      "constant folding regression did not select datatype semantics";
    let conclusion = Option.get (US.classify_fact (B.cached_expression st native)) in
    let result = K.check_node schema []
      { US.kind = US.RewriteRule; conclusion; premises = [] } in
    require (match result with Some (_, pending) ->
        Z.equal pending (if expected then Z.zero else Z.one) | None -> false)
      ("incorrect sorted constant folding: " ^ left ^ " -> " ^ right))
    ["(box (= 12 23))", "(box false)", true;
     "(box (= 12 12))", "(box true)", true;
     "(box (= (+ 12 11) 23))", "(box true)", true;
     "(box true)", "(box (= (* (- 12) 2) (- 24)))", true;
     "(box (= (* 18446744073709551616 18446744073709551616)\
       340282366920938463463374607431768211456))", "(box true)", true;
     "(mix (+ 12 11) (= 12 23))", "(mix 23 false)", true;
     "(box (< (+ 12 11) 23))", "(box false)", true;
     "(box (and (= 12 23) (>= 23 12)))", "(box false)", true;
     "(box (not (= 12 23)))", "(box true)", true;
     "(box (=> (= 12 12) (= 12 23)))", "(box false)", true;
     "(box (= (= 12 23) (< 23 12)))", "(box true)", true;
     "(box (ite (= 12 23) false true))", "(box true)", true;
     "(box (xor (= 12 23) true false))", "(box true)", true;
     "(box (= 12 23))", "(box true)", false;
     "(box (= 12 12))", "(box false)", false;
     "(box (= (+ 12 11) 24))", "(box true)", false;
     "(box (and (= 12 23) (>= 23 12)))", "(box true)", false;
     "(box (fakeEq 12 23))", "(box false)", false;
     "(mix (fakeAdd 12 11) false)", "(mix 23 false)", false]

let sorted_quantifier_flattening () =
  let module K = Z3_Proof_Checker in
  let module Q = Z3_Quantifier_Semantics in
  let declarations =
    "(declare-datatype T ((A) (B)))(declare-const x T)\
     (declare-fun k (Bool Bool) Bool)(declare-fun r (T Bool Int) Bool)" in
  (* An independent small reproducer, not a copy of the corpus input. *)
  let assertions, proof = unsat (declarations ^
    "(assert (forall ((p Bool)) (forall ((q Bool)) (= (k p q) p))))\
     (assert (k (= x A) true))(assert (not (= x A)))") in
  let doc, schema = B.marshal_with_datatypes assertions proof in
  let pulls = List.filter (fun e -> e.PS.rule = US.PullQuantifier) doc.PS.entries in
  require (schema.Z3_Datatype_Signature.cases <> [] && pulls <> [])
    "flattening regression did not exercise the sorted pull-quant path";
  require (K.check_document schema doc = Some Z.zero)
    "sorted universal flattening remained an obligation";
  require (K.diagnostic_result (K.diagnose_document schema doc) = Some Z.zero)
    "sorted flattening diagnostics disagree";
  List.iter (fun e ->
      require (e.PS.premise_ids = [] && Q.check_flatten e.PS.formula)
        "native pull-quant did not have the expected binder certificate";
      match e.PS.formula with
      | A.App (_, [A.Quantifier (A.Forall_k, outer, _,
          A.Quantifier (A.Forall_k, inner, _, body));
          A.Quantifier (A.Forall_k, combined, _, body')]) ->
          require (outer = [A.bool_sort] && inner = [A.bool_sort] &&
                   combined = outer @ inner && body = body')
            "native Boolean binder blocks or body changed"
      | _ -> failwith "unexpected native pull-quant shape") pulls;
  let c = context () in
  let check expected left right =
    let native = List.hd (parse c
      (declarations ^ "(assert (= " ^ left ^ " " ^ right ^ "))")) in
    let st = B.marshal_expressions (B.empty_state ()) [native] in
    let formula = B.cached_expression st native in
    require (Q.check_flatten formula = expected)
      ("incorrect flattening certificate: " ^ left ^ " -> " ^ right);
    let node = { US.kind = US.PullQuantifier;
      conclusion = Option.get (US.classify_fact formula); premises = [] } in
    let accepted = function Some (_, pending) -> Z.equal pending Z.zero | None -> false in
    require (accepted (K.check_node schema [] node) = expected)
      "sorted node dispatch disagrees with flattening check";
    match formula with
    | A.App (f, args) ->
        require (not (Q.check_flatten (A.App ({ f with A.interp = None }, args))))
          "uninterpreted equality lookalike justified flattening"
    | _ -> failwith "expected equality in flattening fixture"
  in
  check true
    "(forall ((a T)) (forall ((b Bool) (n Int)) (r a b n)))"
    "(forall ((a T) (b Bool) (n Int)) (r a b n))";
  check true
    "(forall ((a T) (b Bool) (n Int)) (r a b n))"
    "(forall ((a T)) (forall ((b Bool) (n Int)) (r a b n)))";
  check true
    "(forall ((a T)) (forall ((b Bool) (n Int)) (exists ((z T)) (r z b n))))"
    "(forall ((a T) (b Bool) (n Int)) (exists ((z T)) (r z b n)))";
  check false
    "(forall ((a T)) (forall ((b Bool) (n Int)) (r a b n)))"
    "(forall ((b Bool) (n Int) (a T)) (r a b n))";
  check false
    "(forall ((p Bool)) (forall ((q Bool)) (= (k p q) p)))"
    "(forall ((p Bool) (q Bool)) (= (k q p) q))";
  check false
    "(forall ((a T)) (exists ((b Bool) (n Int)) (r a b n)))"
    "(forall ((a T) (b Bool) (n Int)) (r a b n))";
  let malformed = List.map (fun e ->
      if e.PS.rule = US.PullQuantifier then { e with PS.formula =
        Z3_Proof_Clause.mk_eq_expr
          (A.Quantifier (A.Forall_k, [A.bool_sort], A.bool_sort,
            A.Quantifier (A.Forall_k, [A.bool_sort], A.bool_sort,
              A.Var (Z.of_int 2, A.bool_sort))))
          (A.Quantifier (A.Forall_k, [A.bool_sort; A.bool_sort], A.bool_sort,
            A.Var (Z.of_int 2, A.bool_sort))) }
      else e) doc.PS.entries in
  require (K.check_document schema { doc with PS.entries = malformed } = None)
    "escaping flattening binders were accepted"

let sorted_quantifier_instances () =
  let module K = Z3_Proof_Checker in
  let module Q = Z3_Quantifier_Semantics in
  let declarations =
    "(declare-datatype T ((C (field Int)) (D)))\
     (declare-fun P (T) Bool)(declare-fun Q (T Int) Bool)\
     (declare-fun R (T T) Bool)" in
  let sources = [
    "(assert (forall ((x T)) (P x)))(assert (not (P D)))";
    "(assert (forall ((x T) (n Int)) (Q x n)))(assert (not (Q D 7)))";
    "(assert (forall ((x T) (y T)) (R x y)))(assert (not (R D (C 7))))";
    "(assert (forall ((x T) (n Int)) (=> (P x) (Q x n))))\
     (assert (P (C 3)))(assert (not (Q (C 3) 7)))"
  ] in
  List.iter (fun source ->
      let assertions, proof = unsat (declarations ^ source) in
      let doc, schema = B.marshal_with_datatypes assertions proof in
      require (schema.Z3_Datatype_Signature.cases <> [])
        "sorted instantiation regression omitted its datatype signature";
      let instances = List.filter_map (fun e -> match e.PS.rule with
          | US.QuantifierInstantiation args -> Some (args, e.PS.formula)
          | _ -> None) doc.PS.entries in
      require (instances <> []) "sorted proof omitted instantiation parameters";
      require (K.check_document schema doc = Some Z.zero)
        ("sorted quantifier instance remained unchecked: " ^ source);
      require (K.diagnostic_result (K.diagnose_document schema doc) = Some Z.zero)
        "sorted instantiation diagnostics disagree";
      List.iter (fun (args, formula) ->
          require (Q.check args formula) "typed quantifier substitution was not checked";
          require (not (Q.check [] formula)) "missing typed bindings were trusted";
          require (not (Q.check (args @ args) formula)) "extra typed bindings were trusted";
          require (not (Q.check
            (List.map (fun a -> A.Var (Z.zero, A.get_sort a)) args) formula))
            "escaping typed substitution variables were trusted";
          if List.length args > 1 then
            require (not (Q.check (List.rev args) formula))
              "typed de Bruijn binding order was ignored";
          match formula with
          | A.App (f, [A.App (n, [A.Quantifier (_, bs, t, body)]) as negative; inst]) ->
              require (not (Q.check args (A.App ({ f with A.interp = None },
                [negative; inst]))))
                "an uninterpreted disjunction lookalike was trusted";
              require (not (Q.check args (A.App (f,
                [A.App ({ n with A.interp = None },
                   [A.Quantifier (A.Forall_k, bs, t, body)]); inst]))))
                "an uninterpreted negation lookalike was trusted";
              require (not (Q.check args (A.App (f,
                [negative; Z3_Proof_Clause.false_expr]))))
                "an incorrect typed instance was trusted";
              require (not (Q.check args (A.App (f,
                [A.App (n, [A.Quantifier (A.Exists_k, bs, t, body)]);
                 inst]))))
                "an existential antecedent justified universal instantiation"
          | _ -> failwith "unexpected sorted instantiation clause") instances;
      let entries = List.map (fun e -> match e.PS.rule with
          | US.QuantifierInstantiation _ -> { e with PS.rule = US.QuantifierInstantiation [] }
          | _ -> e) doc.PS.entries in
      require (match K.check_document schema { doc with PS.entries = entries } with
        | Some pending -> Z.sign pending > 0 | None -> false)
        "invalid sorted substitutions lost their explicit obligations") sources;
  let check_clause clause arguments expected =
    let c = context () in
    let inputs = parse c (declarations ^ "(assert " ^ clause ^ ")" ^
      String.concat "" (List.map (fun term ->
        "(assert (= " ^ term ^ " " ^ term ^ "))") arguments)) in
    let st = B.marshal_expressions (B.empty_state ()) inputs in
    match List.map (B.cached_expression st) inputs with
    | formula :: bindings ->
        let args = List.map (function A.App (_, [term; _]) -> term
          | _ -> failwith "malformed sorted test binding") bindings in
        require (Q.check args formula = expected)
          ("unexpected sorted quantifier instance: " ^ clause);
        let schema = N.view_datatypes st.B.retained_sorts in
        let node = { US.kind = US.QuantifierInstantiation args;
          conclusion = Option.get (US.classify_fact formula); premises = [] } in
        require ((match K.check_node schema [] node with
          | Some (_, pending) -> Z.equal pending Z.zero
          | None -> false) = expected)
          ("sorted node dispatch disagrees for nested instantiation: " ^ clause)
    | [] -> failwith "missing sorted instantiation fixture"
  in
  check_clause
    "(or (not (forall ((x T) (b Bool)) (or (P x) b)))\
         (or (P D) (forall ((y T)) (P y))))"
    ["D"; "(forall ((y T)) (P y))"] true;
  check_clause
    "(or (not (forall ((x T)) (exists ((y T)) (R x y))))\
         (exists ((y T)) (R D y)))"
    ["D"] true;
  check_clause
    "(or (not (forall ((x T)) (forall ((y T)) (R x y))))\
         (forall ((y T)) (R D y)))"
    ["D"] true;
  check_clause
    "(or (not (forall ((x T) (n Int))\
                (exists ((y T)) (and (Q x n) (R x y)))))\
         (exists ((y T)) (and (Q D 7) (R D y))))"
    ["D"; "7"] true;
  check_clause
    "(or (not (forall ((x T) (b Bool))\
                (exists ((y T)) (or b (R x y)))))\
         (exists ((y T)) (or (forall ((z T)) (P z)) (R D y))))"
    ["D"; "(forall ((z T)) (P z))"] true;
  check_clause
    "(or (not (forall ((x T)) (exists ((y T)) (R x y))))\
         (exists ((y T)) (R y D)))"
    ["D"] false;
  check_clause
    "(or (not (forall ((x T) (n Int))\
                (exists ((y T)) (and (Q x n) (R x y)))))\
         (exists ((y T)) (and (Q D 7) (R D y))))"
    ["7"; "D"] false

let erased_refinement_guards () =
  (match Z3_Seq_Semantics.nth [] Z.zero with
   | _ -> failwith "out-of-range sequence access returned a value"
   | exception Match_failure _ -> ())

let proof_callback_exceptions () =
  let c = context () in
  ignore (Z3native.eval_smtlib2_string c "(set-option :produce-proofs true)(assert false)");
  let registration = Z3native.set_proof_check_callback c
      (fun _ _ -> failwith "proof callback exception") in
  (match Z3native.eval_smtlib2_string c "(check-sat)(check-sat)" with
   | _ -> failwith "callback exception was swallowed"
   | exception Failure message ->
       require (message = "proof callback exception") "callback exception was replaced");
  let replacement = Z3native.set_proof_check_callback c (fun _ _ -> "recovered") in
  require (Z3native.eval_smtlib2_string c "(check-sat)" = "unsat\nrecovered\n")
    "callback exception poisoned later evaluations";
  let invalid = Z3native.set_proof_check_callback c (fun _ _ -> "bad\000report") in
  (match Z3native.eval_smtlib2_string c "(check-sat)" with
   | _ -> failwith "embedded null in callback report was truncated"
   | exception Invalid_argument _ -> ());
  let oom = Z3native.set_proof_check_callback c (fun _ _ -> raise Out_of_memory) in
  (match Z3native.eval_smtlib2_string c "(check-sat)" with
   | _ -> failwith "callback out-of-memory exception was swallowed"
   | exception Out_of_memory -> ());
  Z3native.clear_proof_check_callback c;
  List.iter (fun token -> ignore (Sys.opaque_identity token))
    [registration; replacement; invalid; oom]

let proof_callback_ownership () =
  let c = context () in
  ignore (Z3native.eval_smtlib2_string c "(set-option :produce-proofs true)(assert false)");
  let old = ref (Some (Z3native.set_proof_check_callback c (fun _ _ -> "old"))) in
  let replacement = Z3native.set_proof_check_callback c (fun _ _ -> "replacement") in
  old := None;
  Gc.compact ();
  require (Z3native.eval_smtlib2_string c "(check-sat)" = "unsat\nreplacement\n")
    "collecting an old registration removed its replacement";
  Z3native.clear_proof_check_callback c;
  let owner = ref None in
  owner := Some (Z3native.set_proof_check_callback c (fun _ _ ->
    owner := None;
    Gc.compact ();
    "collected during callback"));
  require (Z3native.eval_smtlib2_string c "(check-sat)" =
    "unsat\ncollected during callback\n") "callback report was freed before native copying";
  require (Z3native.eval_smtlib2_string c "(check-sat)" = "unsat\n")
    "collected registration was not removed";
  let weak = Weak.create 1 in
  let register () =
    let captured = ref c in
    Weak.set weak 0 (Some captured);
    Z3native.set_proof_check_callback c (fun _ _ ->
      ignore (Sys.opaque_identity !captured); "captured context")
  in
  let token = register () in
  Gc.full_major ();
  require (Weak.check weak 0) "live registration lost its closure";
  Z3native.clear_proof_check_callback c;
  Gc.full_major ();
  require (not (Weak.check weak 0)) "unregistration leaked a closure capturing its context";
  ignore (Sys.opaque_identity token);
  ignore (Sys.opaque_identity replacement)

(* Finite-field sorts and operators are marshaled as interpreted terms, so rewrite
   steps taken from the QF_FF certificates are decided by polynomial arithmetic. *)
let structured_sorts () =
  let c = context () in
  let formulas = parse c
      "(declare-const ints (Seq Int))(declare-const bools (Seq Bool))\
       (declare-const chars String)(declare-const nested (Array Int (Array Int Real)))\
       (declare-const indexed (Array (Array Int Int) Bool))\
       (declare-const multi (Array Int Bool Real))\
       (declare-const fp (_ FloatingPoint 8 24))(declare-const field (_ FiniteField 7))\
       (assert (= ints ints))(assert (= bools bools))(assert (= chars chars))\
       (assert (= nested nested))(assert (= indexed indexed))(assert (= multi multi))\
       (assert (= fp fp))(assert (= field field))" in
  let st = B.marshal_expressions (B.empty_state ()) formulas in
  let actual = List.map (fun formula ->
      match B.cached_expression st formula with
      | A.App (_, [a; _]) -> A.get_sort a
      | _ -> failwith "expected a sort fixture equality") formulas in
  let integer = A.SortApp (A.IntSymbol, []) in
  let expected =
    [A.SortApp (A.SeqSymbol, [integer]);
     A.SortApp (A.SeqSymbol, [A.bool_sort]);
     A.SortApp (A.SeqSymbol, [A.SortApp (A.CharSymbol, [])]);
     A.ArraySort ([integer], A.ArraySort ([integer], A.SortApp (A.RealSymbol, [])));
     A.ArraySort ([A.ArraySort ([integer], integer)], A.bool_sort);
     A.ArraySort ([integer; A.bool_sort], A.SortApp (A.RealSymbol, []));
     A.SortApp (A.FloatSymbol (Z.of_int 8, Z.of_int 24), []);
     A.SortApp (A.FiniteFieldSymbol (Z.of_int 7), [])] in
  require (actual = expected) "native sort import lost structural parameters";
  require (List.for_all A.valid_sort actual) "native sort import produced a malformed sort";
  require (integer <> A.BaseSort "Int" &&
           A.SortApp (A.BvSymbol (Z.of_int 8), []) <> A.BaseSort "BV8")
    "opaque names were interpreted as builtin sorts";
  let imported native = fst (B.marshal_sort (B.empty_state ()) native) in
  require
    (imported (Z3native.mk_finite_set_sort c (Z3native.mk_int_sort c)) =
     A.SortApp (A.FiniteSetSymbol, [integer]))
    "native finite-set basis was not preserved";
  List.iter (fun name ->
      let native = Z3native.mk_uninterpreted_sort c (Z3native.mk_string_symbol c name) in
      match imported native with
      | A.BaseSort _ -> ()
      | _ -> failwith ("native opaque sort was interpreted by name: " ^ name))
    ["Int"; "BV8"; "SeqInt"];
  let rec nested n sort =
    if n = 0 then sort else nested (n - 1) (Z3native.mk_seq_sort c sort) in
  let deep = imported (nested 200 (Z3native.mk_int_sort c)) in
  require (A.valid_sort deep) "bounded nested sequence sort was not imported";
  require
    (try ignore (imported (nested 600 (Z3native.mk_int_sort c))); false
     with N.Error message -> message = "Native sort nesting limit exceeded")
    "native sort nesting was not bounded";
  let encoding = Z3native.global_param_get "encoding" in
  Fun.protect
    ~finally:(fun () ->
      Z3native.global_param_set "encoding" (match encoding with true, value -> value | _ -> "unicode"))
    (fun () ->
      List.iter (fun encoding ->
          Z3native.global_param_set "encoding" encoding;
          match imported (Z3native.mk_char_sort c) with
          | A.BaseSort _ -> ()
          | _ -> failwith "non-Unicode characters were assigned the Unicode carrier")
        ["ascii"; "bmp"])

let () =
  ignore (N.version ());
  let tests =
    ["structured-sort-identity", structured_sorts;
     "shared-expression-identity", shared_expressions;
     "bitvector-negated-bitwise-transport", negated_bitwise_transport;
     "integer-bitvector-conversion-transport", conversion_transport;
     "bitvector-overflow-transport", overflow_transport;
     "bitvector-internal-division-transport", internal_division_transport;
     "deep-expression-worklist", deep_expression;
     "proof-DAG-cache", proof_cache;
     "exact-native-numerals", exact_numerals;
     "precedence-aware-expressions", pretty_expressions;
     "typed-native-LP-certificate-decoding", native_lp_certificates;
     "native-LP-parameter-walks", lp_parameter_walks;
     "cached-definition-expansion", cached_definition_expansion;
     "ordered-congruence-matching", ordered_congruence_matching;
     "readable-obligation-diagnostics", readable_conditions;
     "readable-same-proof-document", readable_same_proof;
     "readable-edge-conditions", readable_edge_cases;
     "identity-and-binders", identity_and_binders;
     "arithmetic-cast-transport", arithmetic_cast_transport;
     "arithmetic-bound-transport", arithmetic_bound_transport;
     "arithmetic-zero-consecutive-transport", arithmetic_zero_consecutive_transport;
     "arithmetic-product-sign-transport", arithmetic_product_sign_transport;
     "arithmetic-cast-comparison-transport", arithmetic_cast_comparison_transport;
     "arithmetic-guarded-division-transport", arithmetic_guarded_division_transport;
     "arithmetic-modular-normalization-transport", arithmetic_modular_normalization_transport;
     "arithmetic-modular-inverse-transport", arithmetic_modular_inverse_transport;
     "arithmetic-length-transport", arithmetic_length_transport;
     "arithmetic-power-transport", arithmetic_power_transport;
     "arithmetic-signed-remainder-transport", arithmetic_signed_remainder_transport;
     "arithmetic-divisibility-transport", arithmetic_divisibility_transport;
     "arithmetic-unary-identity-transport", arithmetic_unary_identity_transport;
     "arithmetic-absolute-value-transport", arithmetic_absolute_value_transport;
     "arithmetic-quotient-normalization-transport", arithmetic_quotient_normalization_transport;
     "concrete-sort-indexed-datatype-model", concrete_datatype_model;
     "contextual-sorted-datatype-proof-kernel", sorted_datatype_checker;
     "sorted-integer-Farkas", sorted_integer_farkas;
     "sorted-integer-unit-consequences", sorted_integer_unit_consequences;
     "sorted-integer-product-clauses", sorted_integer_product_clauses;
     "sorted-integer-zero-products", sorted_integer_zero_products;
     "sorted-integer-constant-products", sorted_integer_constant_products;
     "sorted-integer-product-equalities", sorted_integer_product_equalities;
     "sorted-integer-product-equality-clauses", sorted_integer_product_equality_clauses;
     "sorted-integer-congruent-products", sorted_integer_congruent_products;
     "sorted-real-product-equality-clauses", sorted_real_product_equality_clauses;
     "sorted-real-product-clauses", sorted_real_product_clauses;
     "sorted-real-constant-products", sorted_real_constant_products;
     "sorted-real-product-equalities", sorted_real_product_equalities;
     "sorted-integer-nonnegative-products", sorted_integer_nonnegative_products;
     "sorted-real-Farkas", sorted_real_farkas;
     "sorted-real-linear-equalities", sorted_real_linear_equalities;
     "sorted-real-product-signs", sorted_real_product_signs;
     "sorted-real-order-clauses", sorted_real_order_clauses;
     "sorted-int-division-clauses", sorted_int_division_clauses;
     "sorted-real-equation-rewrites", sorted_real_equation_rewrites;
     "sorted-typed-epsilon-Skolemization", sorted_epsilon_skolemization;
     "sorted-NNF-certificate-replay", sorted_nnf_replay;
     "sorted-quant-intro-regrouping", sorted_quant_intro_regrouping;
     "sorted-quant-intro-ite-laws", sorted_quant_intro_ite_laws;
     "sorted-direct-ite-rewrites", sorted_direct_ite_rewrites;
     "sorted-int-factor-permutation", sorted_int_factor_permutation;
     "sorted-direct-product-rewrites", sorted_direct_product_rewrites;
     "sorted-elim-unused", sorted_elim_unused;
     "sorted-der", sorted_der;
     "sorted-pull-quant", sorted_pull_quant;
     "scope-guard-name-pair-units", name_pair_units_equivalence;
     "readable-epsilon-provenance", readable_epsilon_provenance;
     "sorted-quantifier-Boolean-rewrites", sorted_quantifier_rewrites;
     "sorted-constant-folding-rewrites", sorted_constant_folding;
     "sorted-native-universal-flattening", sorted_quantifier_flattening;
     "sorted-native-quantifier-instances", sorted_quantifier_instances;
     "malformed-foreign-certificate", malformed_foreign_certificate;
     "erased-refinement-runtime-guards", erased_refinement_guards;
     "proof-callback-exceptions", proof_callback_exceptions;
     "proof-callback-ownership", proof_callback_ownership] in
  let selected = match Array.to_list Sys.argv with
    | [_] -> tests
    | _ :: names -> List.map (fun name -> name, List.assoc name tests) names
    | [] -> tests in
  List.iter (fun (name, test) ->
      test (); Printf.printf "PASS %s\n%!" name) selected
