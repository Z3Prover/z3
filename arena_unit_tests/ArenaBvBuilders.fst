module ArenaBvBuilders

open Z3.Ast.Syntax
module B = Z3.Bv.Syntax
module L = FStar.List.Tot

let variable (w:pos) (name:string) : expr =
  App { decl_name = name; domain = []; range = B.bv_sort w;
        interp = None; int_params = [] } []
let binary (w:pos) (op:decl_kind) (a b:expr) : expr =
  App { decl_name = "binary"; domain = [B.bv_sort w; B.bv_sort w]; range = B.bv_sort w;
        interp = Some op; int_params = [w] } [a; b]
let add (w:pos) (a b:expr) = binary w B.op_add a b
let num (w:pos) (n:int) = B.literal w n
let unary (w:pos) (op:decl_kind) (a:expr) : expr =
  App { decl_name = "unary"; domain = [B.bv_sort w]; range = B.bv_sort w;
        interp = Some op; int_params = [w] } [a]
let nary (w:pos) (op:decl_kind) (args:list expr) : expr =
  App { decl_name = "nary"; domain = L.map (fun _ -> B.bv_sort w) args;
        range = B.bv_sort w; interp = Some op; int_params = [w] } args
