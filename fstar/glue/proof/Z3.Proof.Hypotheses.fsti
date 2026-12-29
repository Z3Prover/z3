module Z3.Proof.Hypotheses

open Z3.Ast.Syntax
open Z3.Proof.Syntax
module C = Z3.Proof.ClausalSemantics
module R = Z3.Proof.Clause
module L = FStar.List.Tot

val lemma_union (rho:C.valuation) (xs ys:list expr)
  : Lemma (requires C.conj_holds rho (add_hypotheses xs ys))
          (ensures C.conj_holds rho xs /\ C.conj_holds rho ys)


let fact_holds (rho:C.valuation) (holds:judgment -> prop) (p:checked_fact) : prop =
  C.conj_holds rho p.hypotheses ==> holds p.conclusion

let rec facts_hold (rho:C.valuation) (holds:judgment -> prop) (ps:list checked_fact)
  : Tot prop (decreases ps) =
  match ps with
  | [] -> True
  | p :: rest -> fact_holds rho holds p /\ facts_hold rho holds rest

let rec judgments_hold (holds:judgment -> prop) (js:list judgment)
  : Tot prop (decreases js) =
  match js with
  | [] -> True
  | j :: rest -> holds j /\ judgments_hold holds rest

val lemma_premises (rho:C.valuation) (holds:judgment -> prop) (ps:list checked_fact)
  : Lemma (requires facts_hold rho holds ps /\ C.conj_holds rho (premise_hypotheses ps))
          (ensures judgments_hold holds (premise_judgments ps))


let rec valid_list (valid:expr -> Tot bool) (es:list expr) : GTot bool (decreases es) =
  match es with
  | [] -> true
  | e :: rest -> valid e && valid_list valid rest

val lemma_valid_union (valid:expr -> Tot bool) (xs ys:list expr)
  : Lemma (requires valid_list valid xs /\ valid_list valid ys)
          (ensures valid_list valid (add_hypotheses xs ys))


val lemma_valid_premises (valid:expr -> Tot bool) (ps:list checked_fact)
  : Lemma (requires (forall (p:checked_fact). L.mem p ps ==> valid_list valid p.hypotheses))
          (ensures valid_list valid (premise_hypotheses ps))


val lemma_valid_remaining (valid:expr -> Tot bool) (hyps:list expr) (concl:expr)
  : Lemma (requires valid_list valid hyps)
          (ensures valid_list valid (remaining_hypotheses hyps concl))


let complements_from_false (rho:C.valuation) (valid:expr -> Tot bool) : prop =
  forall (a b:expr). valid a /\ valid b /\ C.complementary a b /\ not (rho b) ==> rho a

let clause_from_formula (rho:C.valuation) (valid:expr -> Tot bool) : prop =
  forall (e:expr). valid e /\ not (rho e) ==> not (C.clause_holds rho (R.formula_clause e))

val lemma_discharged (rho:C.valuation) (valid:expr -> Tot bool)
                         (h:expr) (es:list expr)
  : Lemma (requires complements_from_false rho valid /\ valid h /\ valid_list valid es /\
                    discharged h es /\ not (C.clause_holds rho es))
          (ensures rho h)


val lemma_remaining (rho:C.valuation) (valid:expr -> Tot bool) (hyps:list expr) (concl:expr)
  : Lemma (requires complements_from_false rho valid /\ clause_from_formula rho valid /\
                    valid_list valid hyps /\ valid concl /\ valid_list valid (R.formula_clause concl) /\
                    C.conj_holds rho (remaining_hypotheses hyps concl) /\ not (rho concl))
          (ensures C.conj_holds rho hyps)
