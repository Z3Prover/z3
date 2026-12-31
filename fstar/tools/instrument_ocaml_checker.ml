open Asttypes
open Parsetree
open Ast_helper

let timed = [
  "Z3_Document_Preparation.prepare_entry_using";
  "Z3_Document_Preparation.prepare_document_using"; "Z3_Definition_Syntax.memoized_expand";
  "Z3_Proof_Syntax.fast_arguments_match";
  "Z3_Bool_Rewrite.boolean_equiv"; "Z3_Bool_Rewrite.boolean_search";
  "Z3_Array_Syntax.equivalent"; "Z3_Arith_Syntax.equivalent";
  "Z3_Proof_ConditionalRewrite.equivalent"; "Z3_Arith_Integer_Rewrite.equivalent";
  "Z3_Quantifier_Vacuity.equivalent";
  "Z3_Arith_Linear_Syntax.check";
  "Z3_Native_Proof.marshal";
  "Z3_Proof_Checker.check_node"; "Z3_Proof_Checker.check_node_cached"; "Z3_Proof_Checker.direct_consequence";
  "Z3_Proof_Checker.equal"; "Z3_Datatype_Soundness.boolean_consequence_at";
  "Z3_Datatype_Soundness.formula";
]

let counted = [
  "Z3_Bool_Rewrite.boolean_height"; "Z3_Bool_Rewrite.boolean_cut";
  "Z3_Bool_NormalForm.normalize"; "Z3_Bool_NormalForm.shannon";
  "Z3_Definition_Syntax.scoped"; "Z3_Definition_Syntax.expand"; "Z3_Definition_Recognition.tautology";
  "Z3_Definition_Syntax.expand_cached"; "Z3_Definition_Syntax.expand_args_cached";
  "Z3_Definition_Syntax.find_expansion";
  "Z3_Arith_Linear_Syntax.linearize"; "Z3_Proof_Syntax.extend_reachable";
  "Z3_Proof_Syntax.arguments_match";
  "Z3_Datatype_Soundness.normalize"; "Z3_Semantics_Core.cut_with_boundaries";
]

let expression text = Parse.expression (Lexing.from_string text)

let apply name args =
  let identifier = match Longident.unflatten (String.split_on_char '.' name) with
    | Some identifier -> identifier
    | None -> invalid_arg ("Invalid profiling identifier: " ^ name) in
  Exp.apply (Exp.ident (Location.mknoloc identifier))
    (List.map (fun arg -> Nolabel, arg) args)

let instrument module_name structure =
  let count = ref 0 in
  let binding binding =
    match binding.pvb_pat.ppat_desc with
    | Ppat_var name ->
        let key = module_name ^ "." ^ name.txt in
        let timing = List.mem key timed in
        if not timing && not (List.mem key counted) then binding
        else
          let label = Exp.constant (Const.string key) in
          let wrap body =
            incr count;
            if timing then
              let thunk = match (expression "fun () -> ()").pexp_desc with
                | Pexp_function (parameters, constraint_, Pfunction_body _) ->
                    Exp.mk (Pexp_function (parameters, constraint_, Pfunction_body body))
                | _ -> assert false in
              apply "Z3_Util_Profile.measure" [label; thunk]
            else Exp.sequence (apply "Z3_Util_Profile.visit" [label]) body in
          let rec function_body expr =
            match expr.pexp_desc with
            | Pexp_function (parameters, constraint_, Pfunction_body body) ->
                { expr with pexp_desc =
                    Pexp_function (parameters, constraint_, Pfunction_body (wrap body)) }
            | Pexp_constraint (body, typ) ->
                { expr with pexp_desc = Pexp_constraint (function_body body, typ) }
            | _ -> invalid_arg ("Unexpected extracted function shape: " ^ key) in
          { binding with pvb_expr = function_body binding.pvb_expr }
    | _ -> binding in
  let structure = List.map (fun item ->
    match item.pstr_desc with
    | Pstr_value (recursive, bindings) ->
        { item with pstr_desc = Pstr_value (recursive, List.map binding bindings) }
    | _ -> item) structure in
  structure, !count

let rewrite path =
  let input = open_in path in
  let structure = Fun.protect ~finally:(fun () -> close_in input) (fun () ->
    let lexbuf = Lexing.from_channel input in
    Location.init lexbuf path;
    Parse.implementation lexbuf) in
  let module_name = Filename.basename path |> Filename.remove_extension in
  let structure, count = instrument module_name structure in
  if count > 0 then begin
    let temporary = path ^ ".profile" in
    let output = open_out temporary in
    Fun.protect ~finally:(fun () -> close_out output) (fun () ->
      let formatter = Format.formatter_of_out_channel output in
      Pprintast.structure formatter structure;
      Format.pp_print_newline formatter ());
    Sys.rename temporary path
  end;
  count

let () =
  let count = Array.fold_left (fun count path -> count + rewrite path)
    0 (Array.sub Sys.argv 1 (Array.length Sys.argv - 1)) in
  if count <> List.length timed + List.length counted then
    failwith (Printf.sprintf "Expected %d profiling functions, instrumented %d"
      (List.length timed + List.length counted) count);
  Printf.printf "Instrumented %d checker functions (profiling build only)\n%!" count
