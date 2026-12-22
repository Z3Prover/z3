# nseq progress

nseq is the sequence and string solver of Z3: an SMT theory (`theory_nseq`) that drives a plug-in
search tree (`stx::search_tree`) over word equations, regex memberships, lengths and the other string
constraints. It is Z3's default string solver since z3-5.5.0. This journal records its progress, newest
entry first: fixes and features on master, the Lean proofs about the solver, proof certificates, and the
issues users report. The [architecture tour](deck/) explains how the parts fit together.

## Where things stand

As of 2026-12-22, on master [`3d30d3a1a`](https://github.com/Z3Prover/z3/commit/3d30d3a1ac0d59f46dfb429952bd77d05049e925)
(2026-12-22). z3-5.5.0 is still the latest release: the fixes merged from 2026-12-06 to 2026-12-19 are on
master and in the Nightly pre-release of 2026-12-19; #12199 and #12139, merged since, are on master only.

The Lean proofs about the solver are in `lean/Z3SeqProofs/NSeq`. They prove the rules of the search
sound against the semantics of the constraints, and the search and its unsat cache sound end to end: when
the search refutes a node, the conflict clause it hands to the SMT core is valid. Theorems are counted
as `theorem` and `lemma` declarations outside comments.

| Area | NSeq modules | Theorems |
|---|---|---|
| Search tree, unsat cache, constraint semantics | `Search`, `Soundness`, `SoundnessRules`, `Guard`, `Constraint` | 209 |
| Word equations and disequations | `Word`, `EqRules`, `DeqRules`, `NielsenSplit`, `EqApprox` | 160 |
| Regex memberships, monadic decomposition, views | `MemRules`, `MemSplit`, `Monadic`, `LightAntimirov`, `Reach`, `ViewProduct` | 178 |
| Letter counting | `LetterCount`, `ProfileAbs` | 107 |
| Lengths and assumptions | `LenAbs`, `LengthAbs`, `LengthSet`, `LengthRules` | 129 |
| Total | 22 modules | 783 |

Not modelled yet: powers, the higher-order operators (`seq.map`, `seq.foldl`, ...), lexicographic order,
negated `str.contains`, `replace_all`, regex equations, string-integer conversion, and model
construction. The whole `Z3SeqProofs` library, which also covers the regex engine, the `seq_regular`
simplifier and the splitting procedure of `seq::monadic` (`Resplit`), has 96 modules and 2,469 theorems.
It has no `sorry` and no axiom declaration, and builds with `--trust=0` and warnings as errors; the
nightly build of 2026-12-18 checked it on all four shards, and it has not changed since.

Open: eight issues reported since the release, two of them with a fix in review (entries of 2026-12-21
and 2026-12-15). Proofs are precise since #12199, but no checker reads nseq proof steps yet; the verified
Lean checker, which #12195 extended to congruence and integer `div` and `mod`, does not cover them.

## Precise proofs and a model fix merged: 2026-12-22

#12199 (entry of 2026-12-21) is merged: a proof step of nseq now lists the facts its rule used, the facts
that the Lean soundness argument relies on (`WalkInv` in `Constraint`, `solve_valid` in `Soundness`).
#12139 fixes a use-after-free in model construction for sequences whose elements are not characters,
such as `(Seq Int)`: a fresh value was freed while the solver computed its length, which can surface
as an internal error. z3-5.5.0 has the defect. A search on 2026-12-22 found no issue about the sequence
solver filed since the review of 2026-12-21.

## Issues after the release, reviewed: 2026-12-21

Eleven issues filed between the integration (2026-12-04) and 2026-12-21 concern the sequence solver. Three
are closed by fixes and eight are open, two of them with a fix in review. A search for "nseq" finds nine
of them; #11982 and #12170 do not name the solver and came from a wider search over string and sequence
terms, read issue by issue.

| Issue | Kind | State |
|---|---|---|
| #11977 | performance regression under `push` | open |
| #11982 | invalid model: `str.replace` with empty strings after `push` | fixed by #11987 |
| #11994 | timeout regression on a quantified sequence query | fixed by #11998 |
| #12024 | a removed string solver option was still accepted (wrong sat) | fixed by #12029 |
| #12040 | sat or unsat becomes unknown on small string problems | open; partly addressed by #12049 |
| #12135 | invalid model: lengths after `push` | open; fix in review (#12163) |
| #12145 | unknown on a quantified `seq.nth` over a datatype field | open |
| #12159 | crash: stack overflow in regex info after `pop` | open; fix in review (#12164) |
| #12170 | invalid model for a String field of a datatype | open |
| #12175 | unsat becomes a timeout on a length bound of `str.from_int` | open |
| #12200 | unsat becomes a timeout, with growing memory, on `str.++`, `str.prefixof` and `str.contains` constraints | open |

## Precise proofs in review: 2026-12-21

#12199 makes the proofs of nseq precise and cheap in seven commits: proof bookkeeping (1-4), covered
premises (5-6) and core closures (7). A proof step now lists the facts its rule used instead of every
source (on one benchmark, 5.2 premises on average instead of 902 for `seq-eq-substitute`), and with
proofs on the solver publishes the same conflict lemma as without. On 478 string benchmarks with a 20 s
limit, proofs on: 476 solved in 104 s of capped time, up from 459 in 540 s; proofs off: unchanged (478
solved, same search statistics). An audit checks each proof step as an SMT obligation with an
independent engine (z3 5.4.1 and its classic string solver): of 1,817 obligations from 86 proofs, none
is invalid and 5 are undecided at the time limit.

Not in the pull request: proofs for unsat-cache hits, split exhaustiveness, rule parameters and skolem
definitions in proof terms, and an export of nseq proofs to a checker such as Lean.

## Fixes for two reported issues in review: 2026-12-15

#12163 gives the unconstrained tokens of a model the lengths that arithmetic assigned (for #12135), and
#12164 computes regex information and nullability without recursion over the nesting depth (for #12159).
Profiled slow sequence and SMT cases left the default unit-test run
([`80cb11f67`](https://github.com/Z3Prover/z3/commit/80cb11f67)).

## Solver parameters take effect: 2026-12-13

`smt.seq.*` parameters given to a solver or a tactic now take effect, and the sequence regex modes are
validated before they are stored (#12105); before, only the solver's constructor read them. In Lean,
`Resplit/MonSearch` shows that the search of `seq::monadic` refines the decision procedure `Decide`, and
three layers of a proof that the derivative closure of a regex is finite landed (`FramesP`,
`ClosureUnion`, `ClosureSeam`). The remaining layers are on hold: they would add termination for
classical regexes only. The library reaches 96 modules and 2,469 theorems.

## Cache cases found in Lean fixed: 2026-12-12

#12087 stops the unsat cache from storing conflicts that rest on facts the node does not store (reads of
the base log, consumed facts, stale views), and matches cached cores by content. The three cases were
found while proving the search and its cache sound in Lean; none was hit on 2,062 benchmark files.
`NSeq.Guard` models the new guards and proves that they make every cache insertion sound
(`gsolve_valid`); NSeq reaches 22 modules and 783 theorems. A CI check (#12119) now verifies the C++
references of the Lean modules, which cite classes and methods by name rather than by line number.
`Resplit/SplitAlgebra` adds the algebraic split of a regex and its instance of `Decide`.

## Negated containment compares lengths: 2026-12-11

#12080 compares lengths in a negated `str.contains` when the search is stuck. In Lean, `Resplit/Decide`
proves correct a procedure that decides membership constraints by splitting them, and
`Resplit/ViewSplit` instantiates it with the view split that `seq::monadic` uses.

## Search proved sound in Lean: 2026-12-10

[`738433726`](https://github.com/Z3Prover/z3/commit/738433726) proves the nseq search sound end to end,
given a contract for the entries of its unsat cache: when the search reports a conflict, no valuation
satisfies the conflict's dependency, so the conflict clause handed to the SMT core is valid
(`solve_valid`). Checking the engine against the contract found three cases that it did not meet (fixed
on 2026-12-12). NSeq has 21 modules and 729 theorems; `NSeq.MemRules` adds the propagation rules of regex
memberships.

## Two wrong unsat answers fixed: 2026-12-09

#12026 and #12058 fix two wrong `unsat` answers of z3-5.5.0: the membership split reported exhaustion
when it had given up, and the length-set encoding let congruence identify counters of two regexes that
the formula equates. #12027 makes the pruning by the unsat cache sound (hidden solver state, dependencies
of cache hits), #12053 fixes a hang of the length abstraction on large loop bounds, and #12049 decomposes
non-ground regex memberships (part of #12040). Invalid `smt.string_solver` values are rejected when they
are set (#12029). In Lean, NSeq grew from 7 to 17 modules (214 to 587 theorems): letter counting, the
length abstraction and length rules, the length-set encoding, the regular abstraction of word equations,
the Nielsen splits, and the equation and disequation rules.

## First NSeq Lean modules: 2026-12-08

[`0acb70a2d`](https://github.com/Z3Prover/z3/commit/0acb70a2d) formalizes the search rules of nseq in
Lean (`Z3SeqProofs.NSeq`: 7 modules, 214 theorems), including the membership split and the monadic
decomposition, with no `sorry` and only Lean's standard axioms.

## First fixes after the release: 2026-12-06

#11987 invalidates stale sequence snapshots after new arithmetic constraints (an invalid model after
`push`, #11982), #11998 propagates quantified sequence conflicts before E-matching expansion (#11994), and
#12001 prefers short witnesses for shrinking replacements. In Lean, the `seq_regular` simplifier is proved
sound; the library grows from 888 to 1,385 theorems.

## z3-5.5.0 makes nseq the default: 2026-12-05

z3-5.5.0 is the first release with nseq as the default and only string solver; z3-5.4.2 (2026-12-03)
was the last with the classic one.

## c3mv integrated into master: 2026-12-04

#11966 merges the `c3mv` rewrite into master: `theory_nseq` driven by the plug-in search tree, with
facets for word equations, disequations, memberships, powers, lengths and the other string constraints,
and proof objects for its derivations (#11816). The classic `theory_seq`, removed on the branch by
#11908, is gone. The Lean library `Z3SeqProofs` arrives with 52 modules and 888 theorems.

## How nseq got here

The public history of nseq has three eras. From March to June 2026, branch `c3` ported the ZIPT string
solver to Z3, largely as supervised coding-agent tasks. From June to November its components landed on
master one by one: regex derivatives with ranges, the `seq_split` port, the monadic regex solver, powers
and the generalized Parikh engine. From September, branch `c3mv` rewrote the solver around the plug-in
search tree; it was integrated on 2026-12-04 (#11966). Branch `z3-tacas`, forked from the `c3` line
(last commit 2026-09-17), is the reference point for the performance work ahead.

## About this journal

Entries are dated in UTC and cite public evidence: pull requests, issues, commits on master and release
tags. Figures come with their definition; the queries behind the figures in the architecture tour are in
its refresh plans (`doc/nseq-progress/deck/refresh/`). Contributions are described by role, not by name.
The page is rendered from `NSeqProgress.md` by `scripts/nseq_progress_page.py` and published on CoZ3.
