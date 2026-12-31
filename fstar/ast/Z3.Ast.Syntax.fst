module Z3.Ast.Syntax

(* ----------------------------------------------------------------- *)
(* Sorts                                                               *)
(* ----------------------------------------------------------------- *)

(* Interpreted sort identities are structural, never parsed from display
   names. BaseSort is an opaque declaration identity supplied by the
   importer; SortApp also permits registered extension families. *)
let lemma_expr_kinds_disjoint (e:expr)
  : Lemma ((Var? e <==> ~(App? e \/ Quantifier? e)) /\
           (App? e <==> ~(Var? e \/ Quantifier? e)) /\
           (Quantifier? e <==> ~(Var? e \/ App? e)))
  = ()

(* A closed App/Var (sub-)expression evaluates independently of the
   environment past the ambient variables it can see. For the
   App/Var cases this needs no assumption on the interpretation; the
   Quantifier case additionally requires that `interp_quant` respect
   extensional equality of `body_sem` (true of any interpretation
   that does not inspect `body_sem`'s source code, which is the only
   sensible kind), so it is recorded here as an explicit hypothesis
   on `i` rather than baked into `interpretation` itself. *)
