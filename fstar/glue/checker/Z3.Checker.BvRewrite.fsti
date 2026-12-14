module Z3.Checker.BvRewrite
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
module B = Z3.Bv.RewriteDispatch

fn check_bitvector_rewrite (source target:expr)
  requires emp
  returns accepted:bool
  ensures pure (accepted == B.check source target)
{
  B.check source target
}
