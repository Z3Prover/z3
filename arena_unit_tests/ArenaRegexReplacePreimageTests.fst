module ArenaRegexReplacePreimageTests
#lang-pulse

open Pulse.Lib.Pervasives
open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Semantics
module I = FStar.UInt32
module L = FStar.List.Tot
module N = Z3.Regex.ReplacePreimageDispatch
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module K = Z3.Regex.LoopDispatch
module M = Z3.Regex.MembershipDispatch
module A = Z3.Seq.ReplaceAllDispatch
module G = Z3.Seq.GroundDispatch
module C = Z3.Seq.ScalarDispatch

let word =
  App { decl_name="word"; domain=[]; range=G.string_sort; interp=None; int_params=[] } []
let text (xs:list int) =
  App { (S.decl G.op_string_literal "String" [] G.string_sort) with int_params=xs } []
let a = text [97]
let b = text [98]
let c = text [99]
let d = text [100]
let e = text [101]
let ra = M.to_re a
let rb = M.to_re b
let rc = M.to_re c
let rd = M.to_re d
let re = M.to_re e
let union = H.binary op_re_union "re.union"
let cat = H.binary op_re_concat "re.++"
let ab = union ra rb
let any = H.allchar_expr H.string_regex_sort
let replaced = A.application word a b
let preimages =
  [(C.equal replaced b,M.member word ab);
   (M.member replaced (M.to_re (text [98;99])),M.member word (cat ab rc));
   (M.member replaced (H.range_expr a d),M.member word (union ra (union rb (H.range_expr c d))));
   (M.member replaced (union (M.to_re (text [98;99])) (M.to_re (text [100;101]))),
      M.member word (union (cat ab rc) (M.to_re (text [100;101]))));
   (M.member replaced (cat rb (H.star rc)),M.member word (cat ab (H.star rc)));
   (M.member replaced (H.star rb),M.member word (H.star ab));
   (M.member replaced (K.bounded rb 2 4),M.member word (K.bounded ab 2 4));
   (M.member replaced any,M.member word any);
   (M.member replaced (cat any rb),M.member word (cat any ab));
   (M.member replaced ra,C.truth false)]
let algebra =
  [(ab,union rb ra);
   (H.range_expr a d,union ra (union rb (H.range_expr c d)));
   (cat rd re,M.to_re (text [100;101]));
   (union (cat ab rc) (M.to_re (text [100;101])),
      union (M.to_re (text [100;101])) (cat ab rc));
   (M.to_re (text []),S.epsilon_expr H.string_regex_sort);
   (H.range_expr d a,S.empty_expr H.string_regex_sort);
   (H.star ab,H.star (union rb ra));
   (K.bounded ab 2 4,K.bounded (union rb ra) 2 4)]
let originals = L.append preimages algebra
let positive = L.append originals (L.map (fun (x,y) -> y,x) originals)
let corrupt (term:expr) : list expr =
  match term with
  | App decl args ->
    [App {decl with decl_name="forged"} args;
     App {decl with interp=None} args;
     App {decl with domain=G.string_sort::decl.domain} args;
     App {decl with int_params=[17]} args]
  | _ -> []
let negative =
  L.append (L.map (fun (x,_) -> x,C.truth true) preimages)
    (L.append (L.map (fun x -> M.member x rb,M.member word ab) (corrupt replaced))
      (L.append (L.map (fun x -> M.member (A.application word x b) rb,M.member word ab) (corrupt a))
        [(M.member (A.application word (text [97;97]) b) rb,M.member word ab);
         (M.member replaced (K.bounded rb 2 4),M.member word (K.bounded ab 1 4))]))
let cases = L.append positive negative
let cases_length () : Lemma (L.length cases==56) = assert_norm (L.length cases==56)
let preimages_accept () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> N.check x y) preimages)
let algebra_accept () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> N.check x y) algebra)
let negative_controls () : Lemma True =
  assert_norm (L.for_all (fun (x,y) -> not (N.check x y)) negative)

fn run (index:I.t)
  requires emp
  returns result:I.t
  ensures emp
{
  if (I.v index>=44000 && I.v index<44056) {
    cases_length ();
    let e,out=L.index cases (I.v index-44000);
    ArenaReplay.check (Rewrite e out) e out
  } else if (I.v index=44060) {
    let e,out=L.index preimages 0;
    ArenaReplay.check (Rewrite e out) e (C.truth true)
  } else if (I.v index=44061) {
    let e,out=L.index preimages 0;
    ArenaReplay.check (Trans (Rewrite e out) (Refl word)) e word
  } else if (I.v index=44062) {
    let e,out=L.index negative 0;
    let p=Rewrite e out;
    ArenaReplay.check (Trans p (Sym p)) e e
  } else {
    ArenaSequenceHigherAlgebraTests.run index
  }
}
