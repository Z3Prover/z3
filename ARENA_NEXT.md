# ARENA_NEXT — survey of rewrite-rule and lookahead opportunities

Date: 2026-12-29. Source: `arena` at 1786be9a7 plus the fixes listed in §2.
This report mines the arena preprocessors (`arena-simplify`, `arena-pipeline`) for
missing rewrite rules, fixpoint gaps and lookahead opportunities, and compares the three
AIG simplifiers on bit-vector goals. Every number below was measured with the scripts in
`scripts\arena_mine\` (§1); the data lives under `C:\tmp\mine` and `C:\tmp\aig` on the
measurement host.

## 0. Summary

* **Four engine bugs found and fixed** by the mining, each with a regression test that
  fails without the fix (§2). Three of them are in `arena_solve_eqs` and together let the
  pipeline decide 102 more goals outright. They shrink the pipeline's output DAG by 4.5%
  over the 1,273 affected files (QF_UFLIA −10%, QF_UFBV −8.5%).
* **The biggest loss is the arena-simplify growth guard**: 1,084 of 16,532 files (6.6%)
  have their whole goal reverted. Their median unguarded growth is only 3.1%, so every
  shrinking rewrite in the goal is discarded with it. A per-formula guard is the
  highest-value next step (§4).
* **Rule mining** (§3) found 352 verified rewrite candidates that neither engine applies
  and 163 legacy-only rules. Strings (`str.len`/`str.indexof`) and negated
  comparisons/bit tests dominate by file count.
* **Lookahead** (§5): after the pipeline, `ctx-solver-simplify` and `solver-subsumption`
  still shrink the goal in more files than any rewriting follow-up does (1,273 and 1,087
  of about 4,650). Cheap rewriting follow-ups (`simplify`, `propagate-values`, `solve-eqs`)
  mostly grow the goal. Several "lookahead" gains were really solve-eqs bugs, now fixed.
* **AIG** (§6): `aig-arena` and `aig-arena2` reduce more than `aig` (after/before 0.908 and
  0.883 vs 0.917) but are 130× and 730× slower on geometric mean. End to end on 100 BV
  files they solve 42 and 25 files versus 45 for `aig`. Neither is a viable default yet.
  The QF_BV default can now be switched with `tactic.qfbv.aig_engine`.

## 1. Methodology and tools

| script | purpose |
|---|---|
| `corpus.py` | builds the file list (`C:\tmp\mine\files.tsv`: 16,532 files: SMT-LIB theory corpus, `QF_BV_small`, and `C:\bench\inputs\issues`) |
| `dump.py` | runs tagged tactics per file, records status/time/size, optionally saves the goals |
| `compare_goals.py` | pairs two dumps: size ratios per corpus, removed/added subterm patterns |
| `mine_rules.py` | abstracts subterms of the output goals into patterns, asks the engines for their normal forms, verifies candidate rules with z3 and classifies them (new / legacy / arena-isolated / normal-form conflict) |
| `mine_lookahead.py` | `sizes`: follow-up tactics and enabler options after the pipeline; `report`; `attribute`: which patterns each follow-up removes/adds |
| `guard_stats.py` | statistics of the arena-simplify non-expansion guard (goal reverts, kept originals, unguarded growth) |
| `reduce.py` | DAG-preserving delta reducer for repros |
| `aig_compare.py` | `blast` / `aig` / `solve` / `report`: AIG engine comparison |

Pitfalls found while building the tools (both fixed in the scripts):

* `pp.flat_assoc` defaults to true, so printed goals flatten nested associative
  applications. A shared `(bvadd S c)` prints as `(bvadd a c1 c2)`, which looks like a
  missed fold. Always pass `pp.flat_assoc=false` when analysing structure; `num-exprs`
  is unaffected.
* Printed bytes are not a DAG measure: splitting one root into several assertions can
  grow the printed size 20× (let-sharing is per formula) while `num-exprs` shrinks. Use
  `num-exprs` (written to stderr by `(echo "" num-exprs)`) for size comparisons.
* Rule verification must be keyed by markers (`(echo "@@k")`), not output line position:
  one `(error ...)` line shifted every later verdict and produced bogus rules.

## 2. Engine bugs found and fixed

| id | component | symptom | fix | test |
|---|---|---|---|---|
| F1 | `arena_rewriter` normalize | with `arena_dag_aware`, a revisit forwarding one of the requester's own child results (e.g. `(bvor 0 t)→t`) counted `t` as produced twice, so it was treated as shared and `(bvand c1 (bvand c2 x))` was not folded | frame records the forwarded child; `finish` skips produced/shared marking for it | `test_forwarded_child_stays_private` |
| F2 | `arena_rewriter` chain links | a same-op chain link handed up unreduced for the parent to flatten stayed unreduced, e.g. `(and r s true false)`, when the rebuilt link was hash-consed with an already produced (hence shared) node | hand up only if private and flattenable, else reduce it normally | `test_shared_chain_link_is_reduced` |
| F3 | `arena_solve_eqs` export | a kept compound definition rebuilt over rewritten arguments was exported raw: `(= (bvand 7 0) #x10c0)`, `(= 0 0)` | `read_definition` normalizes the exported fact with a private arena rewriter (own arena; proof by modus ponens) | `arena_rewriter`: kept atom with ground argument |
| F4 | `arena_solve_eqs` batch apply | in one batch, `y := -2` retargets the edges of the compound atom `(= y -2)` before that atom is defined as false; the stale `(= -2 -2)` was then hidden from normalization | `apply` declines a compound definition whose variable no longer reduces to itself; normalization then decides it | `arena_rewriter`: batched `x := 4` with `(not (= x 4))` |
| F5 | `assertion_bridge::flatten` | `(not (=> a b))` reaches the arena as one root (goals split `(not (or ..))` only at input) and normalizes to `(not (or (not a) b))`, which was never split: equations inside were not solved, e.g. KeYmaera `water_tank` | `flatten` also splits negated disjunctions (`not_or_elim`, double negation via rewrite); `normalize` renormalizes the new `(not a)` nodes | `arena_rewriter`: `(not (=> (= x 4) (not (p x))))` |

Measurements:

* F1 on the BV subset (`arena-simplify` output bytes): QF_ABV −1.0%, QF_BV −0.7%. Files
  where a second `arena-simplify` pass still shrinks the goal: QF_ABV 53→21, QF_BV 45→32.
  F2 was found on uclid `cache.inv10`.
* F3–F5 (pipeline `num-exprs`, `z3-fix2` vs `z3-fix5`, all 16,532 files): 1,273 files
  change, 1,045 smaller and 192 larger, total ratio 0.955. By corpus: QF_UFBV 0.915
  (207/3), QF_UFLIA 0.901 (143/0), QF_UFNIA 0.968 (180/11), issues-QF_SLIA 0.738,
  QF_AUFLIA 0.123, QF_NIA 0.902 (27/33). QF_BV_small grows by 1.0% (11/61) and QF_LIA by
  0.4% (27/28). Trivially decided outputs rose from 2,161 to 2,263. Printed bytes rise
  1.5% overall, which is the printing artifact described in §1.

All five arena suites pass (`test-arena`: `rewrite_arena`, `arena_rewriter`,
`arena_bv_sharing`, `arena_seq_rewriter`, `arena_theory_plugins`).

### Open solve-eqs issue: kept compound definitions pin symbols

`(= 1 x) (not (= 0 x)) (not (= 0 x))` keeps `(= 1 x)` even with
`arena_solve_eqs_drop_defs`; without the duplicate, `x` is dropped. One copy of the
negated atom becomes the compound definition `(= 0 x) := false`. `definition_symbols`
reads that definition's *original* variable structure, which still mentions `x`, so
`droppable` keeps `x`'s definition alive. The exported fact (F3) is over the current
arguments and no longer mentions `x`. This is the residual in iss-10942
(`(= "VZCCTTfYY8" v)` stays) and similar files. A fix must compute the symbols of the
form actually exported, including `read_definition`'s fallbacks to the original form.
Otherwise a dropped symbol can still occur in the goal, and model reconstruction becomes
unsound.

## 3. Rewrite-rule candidates

`mine_rules.py` on `dump2` (16,532 files; `pp.flat_assoc=false`). A rule is a pattern
`lhs → rhs`, verified by z3 over the pattern's sorts. It is counted only if it is
smaller and applies in the engine's output goals. Totals (arena-simplify / pipeline):
1,202 / 1,227 minimal rules, of which:

* **new** (neither engine applies it): 352 / 391
* **legacy** (legacy `simplify` applies it, arena does not): 163 / 157
* **arena-isolated** (arena rewrites the term in isolation but left it in the goal:
  fixpoint, guard or sharing gaps): 531 / 517
* **normal-form conflicts** (the engines disagree on a normal form): 156 / 162

Top candidates by number of files (arena-simplify; columns: files, occurrences):

**New rules**

| files | occ | rule | corpora |
|---|---|---|---|
| 1255 | 3773 | `(= (str.len s) 0) → (= "" s)` | issues-QF_SLIA, QF_SLIA |
| 772 | 1314 | `(>= (str.indexof s t 0) -1) → true` | issues-QF_SLIA |
| 547 | 626 | `(>= (str.indexof s t 0) 0) → (str.contains s t)` | issues-QF_SLIA |
| 532 | 598 | `(>= (str.len s) (+ 1 (str.indexof s "=" 0))) → true` | issues-QF_SLIA |
| 421 | 424 | `(not (= (str.indexof s t 0) -1)) → (str.contains s t)` | issues-QF_SLIA |
| 350 | 4932 | `(not (and (not a) (not b))) → (or a b)` | QF_UFIDL, QF_BV_small |
| 309 | 314 | `(>= (str.indexof (str.substr s 0 n) t 0) -1) → true` | issues-QF_SLIA |
| 283 | 1342 | `(not (bit2bool 0 x)) → (= #b0 x)` (1-bit) | QF_BV_small, QF_BV |
| 175 | 6173 | `(not (<= x (+ -1 y))) → (<= y x)` (Int) | QF_IDL, QF_UFNIA |
| 142 | 690 | `(not (>= x 1)) → (<= x 0)` (Int) | issues-QF_SLIA, QF_IDL |
| 130 | 1640 | `(not (bit2bool 31 x)) → (bvsle 0 x)` | QF_BV_small |
| 119 | 119 | `(and (<= x 2) (= x 1)) → (= x 1)` (bound subsumption) | issues-QF_SLIA |
| 102 | 198 | `(not (bvsle x 0)) → (bvsle 1 x)` | QF_BV_small, QF_ABV |
| 100 | 185 | `(or (and a b) (not b)) → (or a (not b))` | QF_UFBV |
| 56 | 112 | `(bvmul v (ite c 1 0)) → (ite c v 0)` | QF_ABV, QF_UFBV |
| 56 | 1376 | `(ite (= x 0) (bvadd x 1) e) → (ite (= x 0) 1 e)` (context substitution) | QF_ABV, QF_UFBV |

**Legacy-only rules** (arena should adopt or deliberately reject)

| files | occ | rule | corpora |
|---|---|---|---|
| 473 | 17294 | `(not (< a b)) → (<= b a)` (Real) | QF_UFLRA, QF_LRA |
| 201–142 | | the same for sums/products (`(not (< (+ ..) c))`, `(not (> ..))`) | QF_UFLRA |
| 72 | 995 | `(= (bvadd a (bvneg b)) 0) → (= a b)` | QF_BV_small |
| 66 | 67 | `(= (bvand x #x80) 0) → (bvsle 0 x)` | QF_BV_small |
| 50 | 159 | `((_ extract 7 0) (bvand #xff (concat a b))) → b` | QF_ABV, QF_BV |
| 49 | 173 | `(bvnot (bvand (bvnot a) (bvnot b))) → (bvor a b)` | QF_BV_small |
| 35 | 186 | `(not (= (not a) b)) → (= a b)` | QF_UFNIA, QF_UFBV |
| 25–21 | | `bvand` masks over `concat` with zero prefixes | QF_ABV, QF_BV |

**Arena-isolated residues** (top: `(+ v 0) → v` 164 files, mostly QF_UFLIA; `(or v v)`
74, mostly QF_UFLRA; `(and v true)` 64). These cluster in the families with the most
guard reverts (§4). The rewrite exists and fires, and then the guard discards it.

**Normal-form conflicts** to settle in one place: `(not (= x 0))` vs `(bvule 1 x)`;
`(bvadd 1 (bvnot x))` vs `(bvneg x)`; `str.len(str.substr ..) = 0` forms; legacy
`simplify` expands `(bvule 1 x)` into extract form, and a later `arena-simplify` does not
undo it. `(then simplify arena-simplify)` grows 25% over `simplify` alone on the BV
subset.

Recommendations, in order: (1) string length/indexof rules (largest file count, all
`issues-QF_SLIA`); (2) negated comparisons, `(not (< a b)) → (<= b a)` for Real and the
Int `±1` forms, which arena currently keeps as `not` of a comparison; (3) BV sign tests
(`bit2bool msb`, `bvule 2^(n-1)`, `bvand msb-mask = 0` → `bvsle 0`); (4) De Morgan
`(not (and (not a) (not b)))`. Legacy applies each of (2)–(4) in some form, so they are
normal-form decisions rather than new reasoning.

### 3.1 Implemented: string index rules (2026-12-29)

`arith_rewriter::arena_seq_compare`, under `arith_arena_rules`. This flag is on for the
arena engines only, so legacy `simplify` output is unchanged. The rule reads a
comparison as a linear form over at most two string atoms:

* `(str.indexof s t i) >= b` with `b <= -1` → `true`; `<= b` or `= b` with `b < -1` → `false`
* `(str.indexof s t 0) >= 0` → `(str.contains s t)`; `= -1` or `<= -1` → `(not (str.contains s t))`
* `(str.len s) - (str.indexof s t i) >= b` → `true` when `t` is a literal and
  `b <= min(1, |t|)` (this covers `(>= (str.len s) (+ 1 (str.indexof s "=" 0)))`)

Test: `arena_seq_rewriter` `length_and_index_bounds`. The `+2` with a one-character
needle and `str.indexof s t n >= 0` must stay unchanged.

**Rejected rule:** `(= (str.len s) 0) → (= s "")` was the mined rule with the most files
(1,255). It is valid, but it hurts the string solver. An ablation on the 1,339 affected
files used `(then arena-pipeline smt)` with a 10 s timeout:

| rules | solved | time (s) |
|---|---|---|
| none | 1211 | 1405 |
| only `str.len = 0 → s = ""` | 1051 | 3236 |
| only `indexof >= -1` | 1213 | 1405 |
| only `indexof ↔ contains` | 1212 | 1457 |
| only `len - indexof >= b` | 1214 | 1443 |
| all but `str.len = 0` (implemented) | 1221 | 1366 |
| all four | 1017 | 3977 |

`string_rules.py` results on the 6,620 string-bearing files (theory/issues QF_S, QF_SLIA,
nologic, ALL), baseline `z3-fix5` vs `z3-str2`:

| measure | baseline | with rules |
|---|---|---|
| `arena-simplify` num-exprs | 798,368 | 794,150 (0.995; 778 smaller, 0 larger) |
| pipeline num-exprs | 605,207 | 601,002 (0.993; 776 smaller, 0 larger) |
| issues-QF_SLIA pipeline num-exprs | 347,764 | 343,666 (0.988) |
| solved, `(then arena-pipeline smt)` 10 s | 6,180 | 6,193 (+14, −1) |
| total time (s) | 4,374 | 4,318 |
| gm time on commonly solved (s) | 0.0495 | 0.0493 |

There were no sat/unsat disagreements. The one lost file needed 5.6 s in the baseline,
close to the 10 s timeout.

Lesson for future rules: logically redundant arithmetic facts about string terms can act
as useful lemmas for the string solver. A rule that turns length arithmetic into a string
(dis)equality must be measured by solving, not by goal size alone.

## 4. Fixpoint and guard gaps

* **Second-pass gains** (`again` follow-up after the pipeline): the goal shrinks in 586 of
  4,677 files (ratio 0.992). The removed patterns are dominated by `(not (and ..))`,
  string equalities and ground `(= 0 0)`. F3–F5 eliminated the ground equalities: all
  seven files with a residual ground equality now decide to `false` in one pass.
* **arena-simplify guard reverts** (`guard_stats.py`, `z3-fix2`): 15,540 files run
  successfully; **1,084 revert the whole goal** (`arena-simplify.goal-reverts`), and
  3,120 keep at least one original formula. Reverts by corpus: QF_UFLIA 154, QF_UFIDL 132,
  QF_UFNIA 114, QF_UFLRA 94, QF_LIA 87, QF_IDL 86, issues-QF_S 79, QF_NRA 44, QF_LRA 43,
  QF_BV 36. Median unguarded growth of the reverted files is 3.1%; 313 of them grow by at
  most 1%. Example: tropical-matrix `constraint-901996` is 44,940 before and 44,993
  unguarded, so it is reverted, losing all its `(or a a) → a` rewrites.
  **Recommendation**: keep every formula whose rewrite shrinks or keeps its own cone
  size, and revert only the growing formulas (by marginal cost). An alternative is to
  allow a small growth budget (≤1%) at the goal level. Either recovers most of the
  "arena-isolated" residues of §3.
* **simplify vs arena-simplify** (`d2_arena_vs_simp`): over the corpus `simplify` output
  is 24.6% larger, but `simplify` is smaller on QF_UFLRA (0.874), QF_AUFLIA (0.942),
  QF_UF (0.993) and QF_LIA (0.995). The causes are the negated real comparisons, nested
  and/or chains that arena keeps unflattened, and `(not (and ..))`.

## 5. Lookahead

`mine_lookahead.py sizes`: base = `(using-params arena-pipeline
:arena_solve_eqs_drop_defs true)` on 5,244 files (4,677 with a base size). Columns: files
where the follow-up ran / reduced the goal / grew it / decided it, total size ratio.

| follow-up | ran | reduced | grew | decided | ratio |
|---|---|---|---|---|---|
| again (pipeline twice) | 4677 | 586 | 0 | 45 | 0.992 |
| arena-simplify | 4675 | 816 | 0 | 21 | 0.996 |
| elim-uncnstr | 4668 | 916 | 3 | 0 | 0.996 |
| ctx-simplify | 4675 | 529 | 313 | 18 | 1.000 |
| solve-eqs | 4673 | 464 | 430 | 31 | 1.075 |
| propagate-values | 4674 | 192 | 529 | 13 | 1.138 |
| propagate-ineqs | 4654 | 481 | 107 | 12 | 1.010 |
| ctx-solver-simplify | 4665 | 1273 | 58 | 955 | 0.637 |
| solver-subsumption | 4649 | 1087 | 0 | 224 | 0.673 |
| simplify | 4676 | 393 | 2467 | 31 | 2.667 |
| pipeline + `arena_query_lookahead` | 4617 | 97 | 0 | 3 | 1.000 |
| `en:` enablers (`simplify` options before arena) | ~4625 | ~425 | ~2380 | ~33 | 2.4–3.6 |
| `ea:arena_lookahead` (pipeline option) | 4620 | 834 | 0 | 24 | 0.997 |

Attribution (`attribute`, top 40 files per follow-up; patterns removed):

* `solver-subsumption`, `ctx-solver-simplify`: clauses `(or (not a) (not b))` and
  `(or (or a b) (not c))`, and equalities over uninterpreted sorts. These need a solver;
  a bounded unit-propagation or subsumption step over the arena's clause roots
  (watching literals, no theory reasoning) would get the propositional part.
* `ctx-simplify`, `propagate-values`: `(not (and a b))`, `(and (not a) (not b))` under
  context, and BV `(= x 0)` facts used under other assertions. Arena has no
  context-dependent value propagation outside `solve_eqs`.
* `solve-eqs` after the pipeline: before F3–F5 these were mostly real arena bugs
  (uninterpreted-sort equalities and CLEARSY/KeYmaera/iss-10942 files). Rechecked with
  `z3-fix5` on the top 80 files, 18 are fully closed. The remainder include the
  compound-definition issue of §2, plus files where legacy `solve-eqs` eliminates
  equations the arena declines: Certora `0841`, stp `cksumcookie_20-ite` (403 KB →
  6.8 KB printed) and `float_req_bl_0684a`.
* `elim-uncnstr`: unconstrained `concat`/`bvadd` chains (BV8 byte assembly). Arena has an
  `elim-unconstrained-arena` tactic; it is not part of the pipeline.
* `lookahead` (query lookahead): byte assembly `(concat #x000000 v)`, `extract` of
  `bvand`, `(bvadd (bvmul a b) c)`.
* Enablers: none of the `simplify` options helps as a pre-pass to arena. `hoist_mul`
  (ratio 0.992) and `push_ite_arith`/`local_ctx` (150 files better each) come closest;
  `blast_eq_value`, `eq2ineq` and `split_concat_eq` are harmful. Arena options
  `arena_lookahead` help 170 files and hurt 30.

Recommendations: (1) a propositional subsumption/unit sweep over clause roots inside the
pipeline (cheap, and it covers most of the solver-based gains that need no theory
reasoning); (2) add `elim-unconstrained-arena` to the pipeline for BV byte-assembly
goals; (3) context-dependent BV value propagation `(= x 0)`, for example as an `ite`
context substitution (cf. the mined `(ite (= x 0) (bvadd x 1) e)` rule); (4) keep
`arena_lookahead` opt-in. It helps more than it hurts but changes little.

### 5.1 Implemented: AIG two-level rules in arena junctions (2026-12-29)

`arena::basic_rewriter::junction` now applies the local rules of `aig.cpp` (`mk_node`) to
n-ary `and`/`or`. The option `arena_aig_rules` is on by default. A literal `x` of the
junction (true under `and`, false under `or`) simplifies its sibling operands:

| aig.cpp rule | n-ary form (`and`; `or` is dual) |
|---|---|
| substitution | `x ∧ (¬x ∨ y ∨ z) → x ∧ (y ∨ z)`, `x ∧ ¬(x ∧ y ∧ z) → x ∧ ¬(y ∧ z)` |
| subsumption | `x ∧ ¬(¬x ∧ y) → x` (the `(or x ..)` form already existed) |
| contradiction | an operand emptied by substitution decides the junction |
| resolution | `(a ∨ b) ∧ (a ∨ ¬b) → a`, `¬(a ∧ b) ∧ ¬(a ∧ ¬b) → ¬a` (binary operands) |

A strengthened operand can enable rules on its siblings
(`x ∧ (¬x ∨ y) ∧ (¬y ∨ z) → x ∧ y ∧ z`), so the junction is reduced again, for at most
four rounds. Test: `arena_rewriter` `test_aig_junction_rules`.

**Use counts decide which rewrites are safe.** In the AIG every rule is applied, because
the AIG is rebuilt anyway. In the arena, the old operand survives if anything else uses it:

* Dropping an operand or deciding the junction is always applied; it never adds a node.
* Replacing an operand is applied only when the operand has exactly one query use
  (`private_use`). This covers rebuilding it smaller, collapsing it to its last literal,
  and resolving two operands. `single_use` alone is not enough: a node created during
  pipeline normalization has no query uses yet, and its physical-use fallback misses users
  that are built later. Measured on the Wolf fmbench files, unguarded pipeline:

  | version | picorv32-pcregs | zipcpu-zipmmu-nomem |
  |---|---|---|
  | rules off | 44,587 | 40,682 |
  | replace without a use check | 77,443 | 40,774 |
  | `single_use` | 44,646 | 40,774 |
  | `private_use` (final) | 44,584 | 40,681 |

  The 77,443 comes from resolution in `or` context over bit-level views of BV `if` terms,
  `(or (and b X) (and ¬b X)) → X`. Each step shrinks locally, but the views are shared with
  the word-level form, so dropping them breaks that sharing.

Measurement: `string_rules.py --params` with the same binary (`z3-aig2`,
`arena_aig_rules` false vs true), on the 5,244 lookahead-survey files. Solving uses
`(then arena-pipeline smt)` with a 10 s timeout.

| measure | rules off | rules on |
|---|---|---|
| `arena-simplify` num-exprs | 23,473,698 | 23,468,998 (0.9998; 77 smaller, 0 larger) |
| pipeline num-exprs | 20,219,214 | 20,201,883 (0.9991; 169 smaller, 7 larger) |
| solved | 3,388 | 3,397 (+20, −11) |
| total time (s) | 19,630 | 19,596 |

There were no sat/unsat disagreements. Most of the solve changes are near-timeout noise:
on the 210 files whose results changed, rerunning the same "off" configuration solved
109 files instead of 102. Gains are largest on QF_ABV (pipeline 0.994), QF_AUFBV (0.997),
QF_BV (0.998), QF_UFBV (0.998) and QF_UFLRA (0.998).
String and QF_BV_small goals do not change.

Remaining regressions: the LCTES WCET files (QF_LIRA/QF_NIRA/QF_NIA) swing both ways in
the pipeline (`smtopt` 2,010 → 164 and `tdf.locals` 4,451 → 1,713, but `fly-by-wire.locals`
5,705 → 5,907). The rules change the Boolean structure solve-eqs works on, and so its
choices. In `fly-by-wire.locals` the units produced by resolution lead to an output that
`smt` cannot solve in 120 s; without the rules it takes 0.5 s. Without resolution this file
shrinks to 5,614 nodes and solves in 0.6 s. On the 210 affected files, though,
resolution improves the pipeline ratio from 0.9948 to 0.9919 with the same number of
larger files, so it stays on.

Cross-root rules remain open. The goal's top-level conjunction is split into separate
assertions, so `(or x y)` and `(or x ¬y)` asserted separately never meet in one junction.
Root literals already reach clauses through solve-eqs. Resolution and subsumption across
roots need the assertion bridge to combine the dependencies and proofs of both premises
(recommendation (1) above).

## 6. AIG engines

`qfbv.aig_engine` (also `tactic.qfbv.aig_engine`) selects the AIG step of the default
QF_BV tactic: `0` = `aig` (default), `1` = `aig-arena`, `2` = `aig-arena2`. Tested by
`src\test\qfbv_default_params.cpp`.

```text
z3 tactic.qfbv.aig_engine=2 file.smt2
```

Method: `aig_compare.py blast` saves the post-bit-blast goals of the BV files
(1,262 ok, 206 time out; median goal 3.3 MB); `aig` runs each engine on a sample of 300
saved goals with a 120 s timeout.

| engine | ok | timeout | decided | sum time (s) | gm time (s) | after/before | gm after/before |
|---|---|---|---|---|---|---|---|
| aig | 262 | 4 | 34 | 14.1 | 0.028 | 0.917 | 0.898 |
| aig-arena | 243 | 15 | 42 | 1691 | 3.67 | 0.908 | 0.844 |
| aig-arena2 | 148 | 118 | 34 | 4781 | 20.4 | 0.883 | 0.836 |

Sizes are over the 140 goals that every engine finished. No sat/unsat disagreements.

* `aig-arena` reduces about 1% more in total and 5–6% more per goal (geometric mean) than
  `aig`, at 130× the time. `aig-arena2` reduces 3.4% more in total, at 730× the time,
  and times out on 40% of the goals (passes 2, cut size 6, rewrite cut size 4, 8 cuts,
  24 candidates, 200,000 trials).
* Examples: Heizmann `modulus_242`: aig 28,077 exprs in 0.02 s, aig-arena 27,888 in 7 s,
  aig-arena2 22,608 in 50 s. BuchwaldFried synthesis goals (85–100k): aig 0.1 s
  (−5…−7%), aig-arena 17–21 s, aig-arena2 20–24 s (−6…−7%).
* End-to-end `check-sat` with the engine switch: see §6.1.

Recommendation: keep `aig` as the default. The arena engines need a cost model first:
budget cut enumeration per node, and stop when a pass gains under 1%. `aig-arena2` in
particular should be bounded by a time/step budget scaled to the goal size, rather than
a fixed trial count, before it is useful in the default tactic.

### 6.1 End-to-end

`aig_compare.py solve`: 100 sampled BV files, `check-sat` with the default QF_BV tactic
and `tactic.qfbv.aig_engine`, 60 s timeout, 4 jobs.

| engine | solved | timeouts | sum time (s) | gm time (s) | aig steps | sum aig time (s) | aig after/before |
|---|---|---|---|---|---|---|---|
| aig | 45 | 55 | 3859 | 10.6 | 86 | 11.9 | 0.983 |
| aig-arena | 42 | 58 | 3902 | 12.8 | 73 | 739 | 0.906 |
| aig-arena2 | 25 | 75 | 4767 | 21.5 | 40 | 680 | 0.935 |

There were no sat/unsat disagreements. The arena engines reduce the AIG step's output
more, but the step's cost moves files past the timeout: `aig-arena` loses 3 of 45
solved files and `aig-arena2` loses 20. ("aig steps" counts the runs that reached the
AIG step before the timeout, so the before/after columns are over different goal sets.)

## 7. Ranked next work

1. **Per-formula growth guard in `arena-simplify`** (§4): it affects 1,084 files and
   recovers most arena-isolated residues. Low risk: it is a policy change in
   `arena_simplify_tactic.cpp`.
2. **Symbols of kept compound definitions** (§2, open issue): drop definitions
   whose symbols are no longer exported. Medium risk: model reconstruction must match
   the exported form exactly.
3. **String rules**: the `str.indexof` rules are done (§3.1). `str.len = 0 → s = ""` was
   measured and rejected.
4. **Negated comparison normal form** for Int/Real and BV sign tests (≈1,000 files), and
   settle the normal-form conflicts with legacy in one place.
5. **Propositional subsumption/unit sweep** in the pipeline (§5).
6. **`elim-unconstrained-arena` in the pipeline** for BV byte assembly.
7. **AIG cost model** before considering `aig-arena`/`aig-arena2` as defaults.

## 8. Reproduction

```powershell
# corpus and dumps (pp.flat_assoc=false is set by the scripts)
python scripts\arena_mine\dump.py --out C:\tmp\mine\dump2 --z3 <z3> --files C:\tmp\mine\files.tsv --jobs 6 `
  --tactic "arena=arena-simplify" --tactic "pipe=(using-params arena-pipeline :arena_solve_eqs_drop_defs true)"
python scripts\arena_mine\compare_goals.py --dump C:\tmp\mine\dump2 --a simp --b arena --out C:\tmp\mine\d2_arena_vs_simp
python scripts\arena_mine\mine_rules.py --dump C:\tmp\mine\dump2 --tag arena --z3 <z3> --out C:\tmp\mine\rules_arena
python scripts\arena_mine\mine_lookahead.py sizes --out C:\tmp\mine\la --z3 <z3> --files C:\tmp\mine\files.tsv
python scripts\arena_mine\mine_lookahead.py report --out C:\tmp\mine\la
python scripts\arena_mine\mine_lookahead.py attribute --out C:\tmp\mine\la --z3 <z3> --per-tactic 40
python scripts\arena_mine\guard_stats.py --files C:\tmp\mine\files.tsv --z3 <z3> --out C:\tmp\mine\guard.jsonl
python scripts\arena_mine\aig_compare.py blast --files C:\tmp\mine\files.tsv --out C:\tmp\aig --z3 <z3>
python scripts\arena_mine\aig_compare.py aig --files C:\tmp\mine\files.tsv --out C:\tmp\aig --z3 <z3> --sample 300
python scripts\arena_mine\aig_compare.py solve --files C:\tmp\mine\files.tsv --out C:\tmp\aig --z3 <z3> --sample 100 --timeout 60
python scripts\arena_mine\aig_compare.py report --out C:\tmp\aig
```

Binaries used: `z3-mine` (1786be9a7 + AIG integration), `z3-fix` (+F1), `z3-fix2`
(+F2), `z3-fix3` (+F3), `z3-fix4` (+F4), `z3-fix5` (+F5).
