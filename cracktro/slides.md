# Cracktro slide list

Ordered slides of this deck, linked by stable Id (`#<id>`), never by position. Format: one `###` section
`<Heading> {#<id>}` per slide, then `####` fields Notes (optional: `illustrative`), Summary, Keywords, Captions,
Visualization (optional, agent-only: `key: value` lines classifying the drawn visualization; see the skill's
`visual-language.md`).
Band headers are generated from `BANDS` in deck.js (they have no deck/ file); list them too, with a Summary starting `Band header (<band>):`.
This deck is about the Z3 Theorem Prover and the agentic workflows in `.github/workflows/*.md` that help maintain it
(one `deck/<id>.js` per slide, loaded by a script tag in index.html). Workflow facts are cited from the repository at a pinned commit.

### z3 {#title}

#### Summary

The title: the Z3 Theorem Prover and the agents that help maintain it, with a link to the Z3Prover/z3 repository.

#### Keywords

z3, theorem prover, smt, agentic workflows, title

#### Captions

- Welcome! Today: Z3, and the agents that help keep it sharp. Where do we start?
- With the solver itself, then the eighteen agentic workflows that run in its repository.

### The solver {#z3}

#### Summary

Band header (product): what Z3 is, which theories it reasons about, where it runs and what it does beyond sat.

#### Keywords

z3, smt solver, product, overview

#### Captions

- First section: Z3 itself. What is it, in one sentence?
- A solver that tells you whether constraints can all be true, and if so, shows you how.

### Ask a question, get a model {#z3-sat-or-unsat}

#### Summary

A small SMT-LIB query with three constraints over two integers; Z3 answers sat and returns the model y = 0, x = 7, verified with the z3-solver package.

#### Keywords

smt-lib, sat, unsat, model, check-sat, get-model, query

#### Captions

- Here's a query: x greater than two, y less than ten, x plus two y equals seven. Is that possible?
- Z3 says sat, and hands back a model: x is seven, y is zero.
- And if it were impossible?
- Then it says unsat, and that answer is a proof of impossibility.

#### Reading

[
  {"type": "code", "text": "(declare-const x Int) (declare-const y Int) (assert (> x 2)) (assert (< y 10)) (assert (= (+ x (* 2 y)) 7)) (check-sat) (get-model)"},
  {"type": "text", "text": "Z3 answers sat, with the model x = 7, y = 0."}
]

#### Rank

total: 84.8
scores: thesis 3, arc 2, focus 3, encoding 2, evidence 3, voice 3, memorability 2
fingerprint: 659560cc4507
rubric: 1
ranked: 2026-12-08
why: Two steps only reach sat; the unsat half of the promise lives in captions, never on the slide.
fix: slide-patterns before/after pair: add a third step flipping one assert to show unsat beside sat; title 'Z3 returns a witness when it can and a proof of impossibility when it can't'.

### One formula, three theories, one answer {#z3-theories}

#### Summary

One SMT-LIB query over a string s, an 8-bit bit-vector n and an array a from bit-vectors to strings; strings force len(s) ≥ 3, bit-vectors cap it at n = #x03, arrays fix s[2] = "!", and Z3 answers sat with the unique s = "z3!" (verified with the z3-solver package; dropping any one assert breaks uniqueness).

#### Keywords

theories, theory combination, strings, bit-vectors, arrays, smt-lib, model, sat

#### Captions

- Do Z3 queries have to stick to one kind of math?
- No. This one mixes a string, an 8-bit number and an array. Guess what s has to be.
- Strings say it starts with z3 and has a third character; bit-vectors say exactly three characters.
- And the array pins that third one to an exclamation mark. s is z3 bang, and no single theory could tell you that.

#### Reading

[
  {"type": "text", "text": "An SMT-LIB query declares a string s, an 8-bit bit-vector n and an array a from bit-vectors to strings, with six asserts. Step by step, each theory narrows s: strings say s starts with \"z3\" and s[2] is a character, so len(s) ≥ 3; bit-vectors say len(s) = n and n < 4, so n = #x03 and s has exactly 3 characters; arrays say a[#x03] = \"!\" and a[n] = s[2], so s[2] = \"!\". Z3 answers sat with s = \"z3!\", n = #x03; dropping any one assert leaves s unforced."},
  {"type": "code", "text": "(declare-const s String)\n(declare-const n (_ BitVec 8))\n(declare-const a (Array (_ BitVec 8) String))\n(assert (str.prefixof \"z3\" s))\n(assert (= (str.len s) (bv2nat n)))\n(assert (bvult n #x04))\n(assert (= (select a n) (str.at s 2)))\n(assert (not (= (select a n) \"\")))\n(assert (= (select a #x03) \"!\"))\n(check-sat)        ; sat\n(get-value (s n))  ; \"z3!\" #x03"}
]

#### Visualization

slide-type: diagram
techniques: custom:character-slots, code-listing, flow-diagram
composition: juxtaposed
animation: progressive-reveal
devices: predict-reveal, highlight, direct-labels, annotation

#### Rank

total: 84.8
scores: thesis 2, arc 3, focus 2, encoding 3, evidence 2, voice 3, memorability 3
fingerprint: 53072791c426
rubric: 1
ranked: 2026-12-08
why: Title names the setup rather than the finding that no single theory alone forces s; nine-line listing crowds the reveal.
fix: visual-language highlight + mute context: dim asserts not in the current theory step; title 'No single theory pins s down; together they force "z3!"'.

### One wrong answer in the core becomes a wrong verdict in every tool {#z3-everywhere}

#### Summary

Every Z3 binding (C++, Python, .NET, Java, JavaScript, OCaml, Go, and Julia via Z3.jl) reaches the same core through the one C function Z3_solver_check, so a wrong answer in the core becomes a wrong verdict in every tool built on Z3, and one fix in the core repairs them all.

#### Keywords

bindings, c api, z3_solver_check, python, java, dotnet, javascript, ocaml, go, julia, soundness, verifiers

#### Captions

- So all these languages ship their own Z3?
- No, they're thin wrappers. Every one of them ends at the same C entry point.
- Then here's a question: what happens if the core is wrong just once?
- Nobody upstream can tell. The verifier, the fuzzer, the type checker all believe it. That's the scary part.
- And the good part?
- One fix down in the core, one release, and everyone above it gets it for free.

#### Reading

[
  {"type": "text", "text": "A layered diagram, bottom to top. The core (src/smt, src/sat, theories) feeds one C API function, Z3_lbool Z3_solver_check(Z3_context c, Z3_solver s), declared in src/api/z3_api.h. Above it, eight binding chips name the call each one makes: C++ Z3_solver_check, Python Z3_solver_check_assumptions, .NET Native.Z3_solver_check, Java Native.solverCheck, JavaScript solver_check_assumptions, OCaml Z3native.solver_check, Go C.Z3_solver_check, and Julia, where Z3.jl wraps the C API. A bus connects them to four tool categories: program verifiers, symbolic execution, test generators and type checkers."},
  {"type": "text", "text": "Step 3 shows an illustrative bug: the core says sat where unsat is right. Every layer turns orange and dashed with a cross mark, from the core up through the C API and every binding, and each tool shows a wrong verdict; none of them notice. Step 4 shows the fix: the core is repaired once, in one commit and one release, and the same path turns blue with check marks, so every tool shows the right verdict."}
]

#### Visualization

slide-type: diagram
analytical-intent: flow
narrative-pattern: anomaly
techniques: flow-diagram, custom:layer-stack
composition: single
animation: progressive-reveal, staged-transition
devices: predict-reveal, highlight, direct-labels, annotation

#### Rank

total: 90.9
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 2, voice 3, memorability 3
fingerprint: 38db985166cf
rubric: 1
ranked: 2026-12-08
why: Dense final frame: eight binding boxes each carry a mono call name plus badges, so the bug/fix colour story competes with API trivia; 'every tool' is asserted over unmeasured tool categories (text-heavy flag is mostly hidden per-step layers).
fix: visual-language mute context: grey out the per-binding call names after step 1 so only the climbing colour carries steps 3-4, and label the tool row 'examples'; keep title 'One wrong answer in the core becomes a wrong verdict in every tool'.

### Optimize climbs from any answer to the best one {#z3-beyond-sat}

#### Summary

Over the integer triangle x + y ≤ 10, x, y ≥ 0, Solver returns the first model (0, 0), worth 0 under 3x + 2y; Optimize maximizes 3x + 2y and lands on the corner (10, 0), worth 30; asking for 3x + 2y > 30 is unsat, so 30 is the optimum (verified with the z3-solver package).

#### Keywords

optimize, maximize, objective, optimum, linear programming, level line, solver, model

#### Captions

- Z3 handed us a model. Is it the best one?
- Not always: plain Solver stopped at zero, zero, worth nothing. Guess where three x plus two y peaks.
- The far corner? x ten, y zero, worth thirty.
- Exactly. And it's proved: ask for more than thirty, and Z3 says unsat.

#### Reading

[
  {"type": "text", "text": "A plot of the integer points with x + y ≤ 10 and x, y ≥ 0, a triangle. Solver returns (0, 0), where 3x + 2y = 0. A dashed level line of 3x + 2y sweeps up to the corner (10, 0), where Optimize finds the maximum 3x + 2y = 30. The half-plane 3x + 2y > 30 is hatched and unsat."},
  {"type": "code", "text": "F = [x + y <= 10, x >= 0, y >= 0]\ns = Solver(); s.add(F)\ns.check()   # sat: x = 0, y = 0\no = Optimize(); o.add(F)\no.maximize(3*x + 2*y)\no.check()   # sat: x = 10, y = 0\ns.add(3*x + 2*y > 30)\ns.check()   # unsat"}
]

#### Visualization

slide-type: data
analytical-intent: comparison
narrative-pattern: reveal
techniques: scatter-plot, code-listing
composition: juxtaposed
animation: staged-transition
devices: predict-reveal, reference-line, direct-labels, annotation

#### Rank

total: 90.9
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 2, voice 3, memorability 3
fingerprint: 3cecd697a9ec
rubric: 1
ranked: 2026-12-08
why: 163 words: code listing duplicates the chart's labels and competes with the peak corner.
fix: visual-language direct-labels on the scatter, trim the code to the three check() lines; title 'Optimize walks from (0,0) to the proven best corner, 30'.

### The agents {#the-agents}

#### Summary

Band header (agents): the size of the Z3 codebase, the maintenance pain points and the inventory of 18 agentic workflows.

#### Keywords

agents, agentic workflows, inventory, codebase

#### Captions

- Next: the agents. Why would a solver need them?
- Because the codebase is big, and a few maintainers can't read all of it every day.

### Two maintainers carry 796k lines {#z3-codebase}

#### Summary

A rescaled big number: Z3's src folder holds about 796k lines of C++; a unit chart of a year's human commits shows two core maintainers writing about four in five, roughly 400k lines of prover per core maintainer.

#### Keywords

codebase, lines of code, commits, maintainers, team size, scale, unit chart

#### Captions

- How much code are we talking about?
- Nearly 796 thousand lines of C++, and every one has to stay sound.
- Big projects have big teams, though. Who writes it?
- Sixty-eight people committed last year, but two maintainers wrote 81% of those commits.
- So each of them looks after about 400 thousand lines?
- Roughly. That is the gap agents are here to help with.

#### Reading

[
  {"type": "text", "text": "Z3's src folder holds 795,945 lines of C++ in 2,262 .cpp and .h files (commit 477eea1, 8 Dec 2026)."},
  {"type": "table", "caption": "Human-authored, non-merge commits to master, 12 months to 8 Dec 2026", "columns": ["Authors", "People", "Commits", "Share"], "rows": [["Core maintainers", "2", "1,503", "81%"], ["Everyone else", "66", "347", "19%"], ["Total", "68", "1,850", "100%"]]},
  {"type": "text", "text": "Perspective: 796k lines divided between two core maintainers is about 398k lines each. Bot and Copilot-agent commits are excluded."}
]

#### Visualization

slide-type: data
analytical-intent: part-to-whole, comparison
narrative-pattern: contextualization, reveal
techniques: unit-chart, big-number
composition: single
animation: progressive-reveal
devices: highlight, perspective, annotation, direct-labels

#### Rank

total: 86.4
scores: thesis 3, arc 2, focus 2, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: e78fd31327b4
rubric: 1
ranked: 2026-12-08
why: Two competing big numbers plus a unit chart and four caption lines crowd one frame; the 398k rescale lands before the unit chart that justifies it.
fix: Rescaled big number recipe (data-stories §8): reveal the unit chart first, then land 398k as the single Peak — 'Each maintainer carries 398k lines of prover'.

### The issue queue refills as fast as it drains {#z3-pain-points}

#### Summary

A mirrored bar chart of Z3's GitHub issues per year from 2019 to 2025: about as many are closed as are opened every year, so the queue is cleared and refilled rather than worked down, and the chores nobody files as issues (sanitizer logs, binding drift, proofs for each change) wait behind it.

#### Keywords

maintenance, issues, issue queue, backlog, bug reports, opened, closed, pain points, mirrored bar chart

#### Captions

- Two maintainers and a giant prover. So where does their year go?
- Into the issue queue. More than four thousand issues arrived between 2019 and 2025.
- Do they ever catch up?
- They do, every year. Almost exactly as many get closed as come in.
- So the queue never shrinks?
- Net change over seven years: plus forty-one. It empties, then refills.
- And the work nobody files as an issue?
- That waits: sanitizer logs, drifting bindings, proofs for each change. That is where agents come in.

#### Reading

[
  {"type": "table", "caption": "Issues on Z3Prover/z3 per calendar year (GitHub issue search, pull requests excluded, run 8 Dec 2026)", "columns": ["Year", "Opened", "Closed", "Net"], "rows": [["2019", "657", "666", "-9"], ["2020", "1,857", "1,778", "+79"], ["2021", "532", "595", "-63"], ["2022", "464", "464", "0"], ["2023", "349", "337", "+12"], ["2024", "243", "217", "+26"], ["2025", "271", "275", "-4"], ["Total", "4,373", "4,332", "+41"]]},
  {"type": "text", "text": "Closed counts are issues closed that year, whenever opened. Only 26 issues filed before 2026 remain open. Not measured: sanitizer logs, binding drift and proofs for each change never enter the queue."}
]

#### Visualization

slide-type: data
analytical-intent: comparison, temporal
narrative-pattern: contrast, reveal
techniques: custom:mirrored-bar-chart, big-number
composition: single
animation: progressive-reveal
devices: direct-labels, annotation, perspective, highlight

#### Rank

total: 78.8
scores: thesis 3, arc 3, focus 2, encoding 2, evidence 2, voice 2, memorability 2
fingerprint: 491ee012e701
rubric: 1
ranked: 2026-12-08
why: Mirrored bars prove balance, not pain: the steep fall in inflow (1,857 to 271) goes unremarked, 'their year goes into the queue' is unsupported, and the chores the band needs sit in an unmeasured text box; three side big numbers repeat the chart's totals.
fix: Mirrored bar chart with annotation (data-stories §8 contrast): drop the 4,373/4,332 duplicates, annotate the shrinking inflow honestly, and give the unfiled chores a measured proxy (e.g. unread sanitizer/CSA reports) — 'The queue stays level; the unfiled chores pile up'.

### 17 agents report, one may propose code {#agent-inventory}

#### Summary

A unit chart of Z3's 18 agentic workflows dropped onto a ladder of write power: 17 only report (through discussions, issues, PR comments or artifacts), one, code-simplifier, may open a pull request, and none may push to a branch.

#### Keywords

inventory, workflows, safe outputs, pull request, write permissions, code-simplifier, unit chart, one in N

#### Captions

- Eighteen agents now watch over Z3. Guess how many are allowed to touch the code itself.
- Most of them never do. Seventeen only write about the code: a discussion here, an issue there, a comment on someone's pull request.
- So the one exception is the code-simplifier, and even it can only ask, by opening a pull request that Copilot reviews.
- And nobody gets the keys to a branch. Many eyes, one pen, and every change still waits at the door.

#### Reading

[
  {"type": "table", "caption": "Agentic workflows in .github/workflows by the strongest write their safe outputs allow (commit 477eea1); reports counted under the first channel declared", "columns": ["Rung", "Channel", "Workflows", "Count"], "rows": [["Push to a branch", "-", "none", "0"], ["Open a pull request", "pull request", "code-simplifier", "1"], ["Report only", "discussion", "academic-citation-tracker, api-coherence-checker, compare-stats-anomaly-reporter, csa-analysis, issue-backlog-processor, release-notes-updater, smtlib-benchmark-finder, workflow-suggestion-agent", "8"], ["Report only", "issue", "a3-python, code-conventions-analyzer, memory-safety-report, pulse-checker-repair, tactic-to-simplifier", "5"], ["Report only", "PR comment", "fstar-nfv-audit, nfv-pr-review, sea-mlir-nfv-audit", "3"], ["Report only", "artifact", "nfv-source-context", "1"]]},
  {"type": "text", "text": "Only code-simplifier declares create-pull-request; no workflow declares push-to-pull-request-branch."}
]

#### Visualization

slide-type: data
analytical-intent: part-to-whole, comparison
narrative-pattern: anomaly, reveal
techniques: unit-chart
composition: single
animation: progressive-reveal, morph
devices: highlight, direct-labels, annotation

#### Rank

total: 97
scores: thesis 3, arc 3, focus 3, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: a80a4b9a50ec
rubric: 1
ranked: 2026-12-08
why: Strong, but a second unit chart right after z3-codebase's makes it less distinct in the band, and 'one may propose code' is retold by code-simplifier-flow.
fix: Keep the unit-chart-on-a-ladder; vary the unit glyph from z3-codebase's squares (agent icons) so the band's two unit charts read differently — '17 agents report, one may propose code'.

### Z3 checks everyone's reasoning; now agents check Z3 {#inspire}

#### Summary

A role-reversal concept: four tool families (program verifiers, symbolic execution, test generators, type checkers) send questions to Z3 and get sat or unsat verdicts back; asked who checks Z3, the same tiles flip into the four agent jobs (code quality, bug hunting, proof checks, community) of the 18 agentic workflows, and the checks now point at Z3 itself.

#### Keywords

concept, role reversal, checker, verifiers, agents, code quality, bug hunting, proof checks, community

#### Captions

- Verifiers, fuzzers, type checkers: they all hand their hardest questions to Z3. So who checks Z3?
- Think about it. When Z3 says unsat, everyone above it just believes it.
- Then the checker needs a checker of its own.
- Right, and that's the flip. The same seats now hold agents: four jobs, eighteen workflows, every arrow pointing back at Z3.
- Where do we start?
- With the job closest to the code: keeping it clean.

#### Reading

[
  {"type": "text", "text": "Step 1: four tiles, program verifiers, symbolic execution, test generators and type checkers, around a Z3 disc; sat and unsat verdicts travel out from Z3 to each tool."},
  {"type": "text", "text": "Step 2: the tools fade and the Z3 disc shows a question mark: who checks Z3?"},
  {"type": "text", "text": "Step 3: the tiles flip into the four agent jobs: code quality 4 agents, bug hunting 5, proof checks 5, community 4, the 18 agentic workflows in .github/workflows. The arrows turn around and green checks travel in to Z3. Answer: now agents check Z3."},
  {"type": "text", "text": "Step 4: the code quality tile stays lit: first job up."}
]

#### Visualization

slide-type: concept
techniques: custom:role-reversal, illustration
composition: single
animation: morph, progressive-reveal
devices: predict-reveal, highlight, direct-labels, annotation

#### Rank

total: 84.8
scores: thesis 3, arc 3, focus 2, encoding 2, evidence 2, voice 3, memorability 3
fingerprint: f6f4054c2ba1
rubric: 1
ranked: 2026-12-08
why: The flip overstates: arrows labelled CHECKED put community and code-quality agents on par with verifying Z3's reasoning, and the 4/5/5/4 per-job counts carry no source; the '18 agentic workflows' label is squeezed between tiles.
fix: Concept interlude, role-reversal (visual-language): label the reversed arrows with what each job actually checks (lint, crashes, proofs, issues), cite the job counts, and give the 18 label its own row — 'Z3 checks everyone; now agents check Z3'.

### Code quality {#code-quality}

#### Summary

Band header (quality): agents that simplify code, check conventions, migrate tactics and compare language bindings.

#### Keywords

code quality, refactoring, conventions, bindings

#### Captions

- First band of agents: code quality. Do they touch code?
- One of them does, and only through a pull request.

### The agent proposes, a maintainer merges {#code-simplifier-flow}

#### Summary

A five-stage flow: a daily schedule (skipped while a previous PR is open) starts a read-only Copilot agent; threat detection scans its patch; a create-pull-request safe output opens a labelled PR that expires after a day; a maintainer decides. Nodes link to the YAML lines.

#### Keywords

code-simplifier, safe outputs, pull request, read-only, threat detection, maintainer

#### Captions

- The code simplifier runs daily. Can it push to master?
- No. The agent is read-only; its only write is one labelled pull request.
- And if nobody reviews it?
- It expires after a day, and a person decides either way.

#### Reading

[
  {"type": "text", "text": "A left-to-right flow: daily schedule, read-only Copilot agent, threat detection, pull request safe output, maintainer. The trigger, agent and pull request nodes open the matching lines of code-simplifier.md."}
]

#### Visualization

slide-type: diagram
techniques: flow-diagram
composition: single
animation: progressive-reveal
devices: direct-labels, evidence-drill

#### Rank

total: 84.8
scores: thesis 3, arc 2, focus 3, encoding 2, evidence 3, voice 3, memorability 2
fingerprint: caddda48fa25
rubric: 1
ranked: 2026-12-08
why: Clean flow, but all five stages carry equal weight so there is no visual peak at the human gate; the steps add captions rather than new marks.
fix: slide-patterns.md process-flow archetype with visual-language.md highlight on the HUMAN GATE (dim stages as they pass, end on the maintainer); title: 'The agent can only propose; a maintainer decides or it expires'

### Only one pattern earns an issue {#code-conventions-analyzer}

#### Notes

illustrative

#### Summary

An illustrative sorting diagram: twelve made-up findings from the prompt's checklist areas meet one rule. The two array + size pairs become [Conventions] issues refactoring to std::initializer_list (create-issue max: 5 per run); the other ten fold into one Code Conventions Analysis discussion under four sections. Posting it closes the older report, and cache memory carries unresolved findings to the next run.

#### Keywords

code conventions, clang-format, modern c++, initializer_list, issue, discussion, close-older-discussions, cache memory

#### Captions

- The conventions agent checks naming, formatting, includes, modern C++ and more, every day. Does each finding become an issue?
- No. One rule decides: only functions taking an array and a size, refactored to std::initializer_list, and at most five a run.
- So what happens to everything else?
- It all lands in one discussion, grouped into four sections.
- And tomorrow, another report on top?
- No, posting it closes the older one, and cache memory carries what's still unresolved.

#### Reading

[
  {"type": "text", "text": "An illustrative diagram, not measured data. Step 1: twelve made-up findings from the prompt's checklist areas. Step 2: one rule, array plus size parameter pair; the two that match become issues titled [Conventions], refactoring to std::initializer_list, in a tray capped at five per run. Step 3: the other ten land in one Code Conventions Analysis discussion. Step 4: posting it closes the older report, and cache memory keeps unresolved findings for the next run."},
  {"type": "table", "caption": "Where the illustrative findings land", "columns": ["Destination", "Findings"], "rows": [["Issue: initializer_list refactoring", "2 (max 5 per run)"], ["Discussion: 1 Coding conventions", "3"], ["Discussion: 2 Modern C++", "3"], ["Discussion: 3 Standard library", "1"], ["Discussion: 4 Z3-specific", "3"]]}
]

#### Visualization

slide-type: diagram
analytical-intent: flow, part-to-whole
narrative-pattern: transformation
techniques: unit-chart, custom:routing-gate
composition: single
animation: morph, progressive-reveal
devices: direct-labels, highlight, annotation, evidence-drill

#### Rank

total: 86.4
scores: thesis 3, arc 3, focus 2, encoding 2, evidence 3, voice 3, memorability 2
fingerprint: c87e650dd6e2
rubric: 1
ranked: 2026-12-08
why: At the last step the findings column is empty, leaving a dead left third, and 'CACHE MEMORY' is labelled twice, splitting attention.
fix: data-stories.md §8 part-to-whole sorting recipe (unit chart that keeps the 12 finding units visible as they route) with one cache-memory annotation; title: 'Twelve findings in, two issues out, the rest in one report'

### Nine tactics became simplifiers {#tactic-to-simplifier}

#### Summary

A measured layer-lift timeline. Left, the der tactic's goal-walking class morphs into the PR #8730 wrapper that registers der_simplifier on the simplifier layer. Right, all 18 issues the weekly agent filed (Feb 21 to Apr 11 2026) appear as chips in the tactic layer; at the peak the 9 that became merged Copilot PRs lift into the simplifier layer. The last step rings nnf and normalize-bounds, each filed three times because the duplicate check searches open issues only.

#### Keywords

tactics, simplifiers, dependent_expr_state_tactic, der, migration, issues, copilot, nnf, normalize-bounds, duplicates

#### Captions

- Z3 has two layers: tactics on whole goals, and newer simplifiers. What does this agent do with them?
- Each week it names a tactic that has no simplifier, in an issue.
- Take der: Copilot turned its eighty-seven line class into a wrapper around a new simplifier.
- How often did that happen?
- The agent filed eighteen issues from February to April.
- And nine of the eighteen landed: Copilot wrote each port and a maintainer merged it.
- What about the rest?
- nnf and normalize-bounds came back three times each, because the duplicate check only searches open issues.

#### Reading

[{"type": "text", "text": "Left: der_tactic.cpp, a tactic class that walks the goal, morphs into the PR #8730 version: an inline mk_der_tactic that wraps der_simplifier in dependent_expr_state_tactic, with both ADD_TACTIC and ADD_SIMPLIFIER registrations (87 goal lines deleted, 42 added in der_simplifier.h). Right: a timeline of all 18 issues labelled tactic-to-simplifier, one chip per issue in the tactic layer. The 9 that led to merged pull requests, each written by Copilot and merged by a maintainer, rise into the simplifier layer. nnf and normalize-bounds were filed three times each because the duplicate check searches open issues only."}, {"type": "table", "caption": "Issues labelled tactic-to-simplifier, 2026 (measured, Z3Prover/z3, as of Dec 8 2026)", "columns": ["Issue", "Filed", "Tactic", "Merged PR"], "rows": [["#8716", "Feb 21", "der", "#8730"], ["#8717", "Feb 21", "nnf", "none"], ["#8718", "Feb 21", "bvarray2uf", "#8729"], ["#8719", "Feb 21", "max-bv-sharing", "#8727"], ["#8720", "Feb 21", "factor", "#8725"], ["#8721", "Feb 21", "cofactor-term-ite", "#8726"], ["#8777", "Feb 26", "blast-term-ite", "#8780"], ["#8778", "Feb 26", "bv1-blast", "#8779"], ["#8950", "Mar 12", "injectivity", "#8955"], ["#8951", "Mar 12", "purify-arith", "none"], ["#8952", "Mar 12", "special-relations", "#8954"], ["#9134", "Mar 26", "nnf", "none"], ["#9135", "Mar 26", "normalize-bounds", "none"], ["#9136", "Mar 26", "reduce-bv-size", "none"], ["#9229", "Apr 4", "nnf", "none"], ["#9230", "Apr 4", "fpa2bv", "none"], ["#9231", "Apr 4", "normalize-bounds", "none"], ["#9279", "Apr 11", "normalize-bounds", "none"]]}]

#### Visualization

slide-type: data
analytical-intent: temporal, part-to-whole
narrative-pattern: transformation, accumulation
techniques: custom:layer-lift-timeline, code-listing
composition: juxtaposed
animation: morph, progressive-reveal
devices: highlight, direct-labels, annotation, evidence-drill

#### Rank

total: 95.5
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 3, voice 3, memorability 3
fingerprint: 9a41cf881c9f
rubric: 1
ranked: 2026-12-08
why: Strong measured layer-lift with a clear peak; only weakness is density (186 words, code block plus 18 chips plus footnote compete at the last step).
fix: visual-language.md progressive disclosure: fade the code card to muted once the timeline starts so the lift owns the peak; title: 'Nine of eighteen weekly issues lifted a tactic onto the simplifier layer'

### Every binding lags somewhere; the agent checks which gaps are real {#api-coherence-checker}

#### Summary

A measured, stepped heat map of seven API families across eight bindings: each cell is the share of the family's C functions the binding's source calls. Rows build up to the peak, where every binding's weakest family is below 80% and only 354 of 817 C functions reach all seven; the last step strikes a false gap (C++ floating point is a naming difference), which is why the daily agent verifies each gap before posting.

#### Keywords

api coherence, bindings, java, dotnet, c++, python, javascript, ocaml, go, rust, heat map, gaps, floating point, discussion

#### Captions

- Eight bindings wrap Z3's C API. Do they all expose the same features?
- For the core, nearly: solver, bit-vectors and arrays are over eighty percent everywhere.
- And further out?
- Coverage drops: JavaScript calls only thirty-nine of eighty-one floating-point functions.
- In fact every binding's weakest family is below eighty percent, and only three hundred fifty-four of eight hundred seventeen functions reach all seven we scanned.
- So that's hundreds of gaps to file?
- Not yet. C++ floating point looks like fifty-three percent, but it's one function under another name.
- That's why the agent checks three to five families a day and posts only gaps it has verified.

#### Reading

[
  {"type": "text", "text": "A heat map built row by row. Solver, bit-vectors and arrays are over 80% in every binding. Datatypes in high-level JS reach 65% (11 of 17); floating point in high-level JS reaches 48% (39 of 81), with no fpa min, max or eq. Every binding's weakest family is below 80%, and only 354 of 817 C functions are called by all seven bindings. The last step strikes the C++ floating-point cell (53%): context::fpa_sort(e, s) covers the fpa_sort_single family, so it is a naming difference, not a gap. Rust is an external crate and was not scanned."},
  {"type": "table", "caption": "Share of each API family's C functions that each binding calls (measured, grep of src/api at 477eea1)", "columns": ["Family", "C functions", "Java", ".NET", "C++", "Python", "JS", "OCaml", "Go", "Rust"], "rows": [["Solver", 40, "90%", "95%", "95%", "98%", "83%", "90%", "98%", "not scanned"], ["Bit-vectors", 40, "98%", "100%", "100%", "98%", "93%", "98%", "85%", "not scanned"], ["Arrays & sets", 22, "100%", "95%", "91%", "95%", "91%", "91%", "95%", "not scanned"], ["Optimize", 29, "93%", "93%", "90%", "100%", "90%", "79%", "86%", "not scanned"], ["Datatypes", 17, "100%", "100%", "94%", "76%", "65%", "88%", "82%", "not scanned"], ["Fixedpoint", 35, "69%", "69%", "63%", "77%", "66%", "63%", "83%", "not scanned"], ["Floating point", 81, "100%", "99%", "53%", "84%", "48%", "96%", "65%", "not scanned"]]}
]

#### Visualization

slide-type: data
analytical-intent: comparison
narrative-pattern: accumulation, anomaly
techniques: heatmap
composition: single
animation: progressive-reveal
devices: highlight, annotation, direct-labels, evidence-drill

#### Rank

total: 86.4
scores: thesis 3, arc 3, focus 2, encoding 2, evidence 3, voice 3, memorability 2
fingerprint: dfb53ad6c2c5
rubric: 1
ranked: 2026-12-08
why: Heatmap leans on printed percentages because purple shades barely differ; subtitle says seven bindings over eight columns, and the 354/817 peak number lives only in captions.
fix: data-stories.md §8 comparison recipe: diverging heatmap with a visible 80% threshold, print 354 of 817 at the peak and drop or footnote the Rust column; title: 'Every binding lags somewhere; the agent checks which gaps are real'

### Bug hunting {#bug-hunting}

#### Summary

Band header (bugs): agents that read sanitizer logs, run static analyzers, triage tool output, watch benchmarks and look for new test inputs.

#### Keywords

bug hunting, sanitizers, static analysis, benchmarks

#### Captions

- Next band: bug hunting. Do the agents find bugs themselves?
- Mostly they run or read tools, then decide what's worth a person's time.

### Two crashes, one root cause, one fix {#memory-safety-report}

#### Summary

Two real AddressSanitizer traces from the weekly Memory Safety Analysis run (PID 5482 in tst_seq_rewriter, PID 5494 in seq_monadic_test) show the same five heap-use-after-free frames; the shared frame asserted_formulas.cpp:176 lights up in both. The agent's one issue, #10704, names that line as the root cause, and a timeline shows Copilot's PR #10707 merging 18 h 23 m after the issue was filed. Evidence opens the issue body with the prompt lines behind it, and the one-issue safe output.

#### Keywords

memory safety, asan, ubsan, heap-use-after-free, stack trace, root cause, asserted_formulas, expr_ref, workflow_run, issue 10704, pr 10707

#### Captions

- Sanitizer CI already prints crash traces. What does an agent add on top?
- It reads them side by side. Here two different tests crashed, and their traces share the same five frames.
- So it's really one bug, not two?
- One. The issue it filed points at line 176 of asserted_formulas.cpp, where has_quantifiers reads an expression the rewriter just freed.
- And did anyone act on it?
- Same day. Copilot opened a four-line fix that afternoon, and it merged eighteen hours after the issue was filed.

#### Reading

[
  {"type": "text", "text": "Two AddressSanitizer traces from the Memory Safety Analysis run on 2026-08-31, both heap-use-after-free, READ of 4 bytes."},
  {"type": "table", "caption": "Access frames, identical in both traces", "columns": ["Frame", "Function", "Location"], "rows": [["#0", "ast::get_kind() const", "ast.h:509:62"], ["#1", "is_app(ast const*)", "ast.h:973:54"], ["#2", "has_quantifiers(expr const*)", "ast.h:1465:12"], ["#3", "asserted_formulas::assert_expr(expr*, app*)", "asserted_formulas.cpp:176:26"], ["#4", "asserted_formulas::assert_expr(expr*)", "asserted_formulas.cpp:183:5"]]},
  {"type": "text", "text": "PID 5482 came from tst_seq_rewriter and PID 5494 from seq_monadic_test. Frame #3 is highlighted in both."},
  {"type": "text", "text": "The agent filed issue #10704, labelled bug, memory-safety and automated-analysis, naming one root cause: has_quantifiers(e) reads e after the rewriter freed it at asserted_formulas.cpp:176; fix by holding e in an expr_ref."},
  {"type": "table", "caption": "Timeline, 2026-08-31 UTC", "columns": ["Time", "Event"], "rows": [["01:11", "Issue #10704 filed"], ["18:53", "Copilot opens PR #10707"], ["19:34", "PR merged (+4 −3), issue closed as completed"]]}
]

#### Visualization

slide-type: data
analytical-intent: comparison, flow
narrative-pattern: reveal, journey
techniques: custom:trace-match, code-listing, timeline
composition: juxtaposed
animation: progressive-reveal
devices: highlight, annotation, direct-labels, evidence-drill

#### Rank

total: 95.5
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 3, voice 3, memorability 3
fingerprint: 485155e8aba2
rubric: 1
ranked: 2026-12-08
why: Focus: about 196 words at the last step; two full five-frame traces plus the timeline's mono timestamps make a dense final frame even though the highlight guides the eye.
fix: visual-language highlight with muting: dim frames #0-#2 and #4 in both traces once the match lands so only the :176 rows and the issue card stay bright; keep title 'Two crashes, one root cause, one fix'.

### The analyzer's pages, sorted into what changed {#csa-analysis}

#### Notes

illustrative

#### Summary

An illustrative sorting diagram: scan-build writes one HTML page per finding; the agent files them under checker families (core, cplusplus, unix, deadcode, security), marks what is new or resolved since the last run from cache memory, and posts one weekly discussion that closes the older one.

#### Keywords

clang static analyzer, scan-build, static analysis, checker families, cache memory, weekly, discussion, close-older-discussions

#### Captions

- Static analysis on a codebase this size spits out a folder of report pages. Does anyone actually open them?
- Rarely, so the agent does: every week it builds Z3 under scan-build and files each page under its checker family.
- Okay, but a sorted pile is still a pile. What makes it worth reading?
- The diff. It keeps last week's results in cache memory, so the report leads with what's new and what got fixed.
- And where does that land?
- In one discussion. The older one closes, and the agent never touches the code itself.

#### Reading

[
  {"type": "text", "text": "An illustrative diagram, not measured data. Step 1: scan-build writes one HTML page per finding into /tmp/csa-report. Step 2: the agent files every page under its checker family. Step 3: compared with the previous run kept in cache memory, some findings are marked new and some resolved. Step 4: one weekly discussion titled [CSA] Weekly Report; the older one is closed."},
  {"type": "table", "caption": "Checker families the agent groups by (counts illustrative)", "columns": ["Family", "Covers", "Pages"], "rows": [["core.*", "null dereference, division by zero", "5"], ["cplusplus.*", "memory management, object lifetime", "6"], ["unix.*", "memory", "4"], ["deadcode.*", "dead code, logic errors", "7"], ["security.*", "security", "2"]]},
  {"type": "text", "text": "Discussion sections: summary by checker family, changes since last run, high-priority findings, top affected files, the full report collapsed, and the command to reproduce locally."}
]

#### Visualization

slide-type: diagram
analytical-intent: part-to-whole, comparison
narrative-pattern: transformation
techniques: unit-chart, custom:sorting-bins
composition: single
animation: morph, progressive-reveal
devices: direct-labels, highlight, annotation, evidence-drill

#### Rank

total: 86.4
scores: thesis 2, arc 3, focus 2, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: bb907f06dd19
rubric: 1
ranked: 2026-12-08
why: Thesis reads more as a description than a finding, and the last step crowds bins, legend, report card and footnote together.
fix: data-stories §8 'what changed' recipe: mute unchanged pages harder and let only new/resolved marks carry accent; title 'Only what changed since last week reaches the report'.

### The tracker gets one issue, not the analyzer's noise {#a3-python}

#### Notes

illustrative

#### Summary

An illustrative sieve of unit dots: a3 reports findings on the Python bindings; the agent drops most through the sieve as false positives (style only, intentional design, test or generated code, overly strict) and keeps a few; a gate opens an issue only for two or more, otherwise noop; the survivors become the bullets of one [a3-python] issue, with false positives and raw output collapsed. The threshold links to the prompt lines.

#### Keywords

a3-python, python, triage, false positives, threshold, issue

#### Captions

- Static analyzers are noisy. Doesn't a weekly scan flood the tracker?
- No: the agent throws most findings out, and writes down why.
- And one survivor isn't enough. Only two or more open a single issue, with the noise folded inside.

#### Reading

[
  {"type": "text", "text": "Illustrative sieve: a3 reports 32 findings on src/api/python/z3. The agent dismisses 29 as false positives (style only, intentional design, test or generated code, overly strict) and keeps 3 likely true positives. A gate opens an issue only for 2 or more; 0 or 1 ends in noop. The 3 become one [a3-python] issue labelled bug, automated-analysis and a3-python, with false positives and raw a3 output collapsed. The counts are made up; the reasons, rule and issue layout come from the prompt."}
]

#### Visualization

slide-type: diagram
analytical-intent: part-to-whole, flow
narrative-pattern: transformation
techniques: unit-chart, custom:sieve
composition: single
animation: morph, progressive-reveal
devices: highlight, direct-labels, annotation, evidence-drill

#### Rank

total: 80.3
scores: thesis 3, arc 2, focus 2, encoding 2, evidence 3, voice 3, memorability 2
fingerprint: dfeefb599936
rubric: 1
ranked: 2026-12-08
why: Encoding: at the last step the sieve is a large empty bottle outline with the dismissed dots parked beneath it, so the container shape is decoration rather than the 32-to-3 reduction; the sieve-and-sort idea also echoes csa-analysis and smtlib-benchmark-finder.
fix: data-stories §8 part-to-whole unit chart: keep all 32 dots in one row, grey 29 in place with their reason labels, and draw the 3 accent survivors travelling through the 2+ gate into the issue bullets; title 'Of 32 findings, three reach the tracker as one issue'.

### Each 30-hour look-back overlaps the last {#compare-stats-anomaly-reporter}

#### Summary

A stepped schedule timeline: runs every 12 hours each read the previous 30, so consecutive windows share 18 hours and every hour is read by two or three runs; each run opens a discussion and close-older-discussions closes the previous one.

#### Keywords

benchmarks, anomalies, crashes, cron, schedule, overlap, look-back window, close-older-discussions

#### Captions

- It runs every twelve hours but reads thirty. Why the mismatch?
- On purpose: each window overlaps the last by eighteen hours.
- So every hour gets read by two or three runs, and a transient failure between runs is still seen.
- Won't that pile up duplicate reports?
- No, each run closes the older discussion, so only the newest stays open.

#### Reading

[
  {"type": "text", "text": "A schedule timeline, not measured data, from 0 to 60 hours. Runs at 30, 42 and 54 hours each read the previous 30 hours, so consecutive windows overlap by 18 hours. Each run opens a discussion and the previous one is closed. A strip below shows that, with runs every 12 hours, every hour is read by 2 or 3 runs."},
  {"type": "table", "caption": "Look-back windows (schedule)", "columns": ["Run at", "Reads", "Discussion"], "rows": [["30 h", "0 to 30 h", "closed by the next run"], ["42 h", "12 to 42 h", "closed by the next run"], ["54 h", "24 to 54 h", "open"]]}
]

#### Visualization

slide-type: data
analytical-intent: temporal
narrative-pattern: accumulation
techniques: timeline
composition: single
animation: progressive-reveal
devices: direct-labels, highlight, annotation, evidence-drill

#### Rank

total: 92.4
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: 1a10ed3f1351
rubric: 1
ranked: 2026-12-08
why: Focus: the ×2/×3 strip, footnote and closed/open discussion chips compete at the last step; the slide is about schedule mechanics more than anomalies.
fix: visual-language timeline with highlight: fade closed discussions and footnote, peak on one transient failure caught by two windows; title 'A failure between runs is still read twice'.

### New test inputs live outside the official set {#smtlib-benchmark-finder}

#### Summary

An illustrative boundary map: a monthly GitHub search drops candidate SMT-LIB benchmark repositories next to the official set (smtlib.org, Zenodo, SMT-LIB/* repos); official ones are absorbed and skipped, unsure ones are kept, ones already reported move to cache memory, homework and empty repos are crossed out, and only new ones reach the monthly discussion.

#### Keywords

smt-lib, benchmarks, zenodo, community, monthly, cache memory, exclusion, discussion

#### Captions

- Can an agent find bugs without reading any code?
- Yes, by finding new inputs. Once a month it searches GitHub for SMT-LIB benchmark repositories.
- Anything in the official set is skipped. If it's unsure, it keeps the repo.
- What about last month's finds? Cache memory remembers them, and homework or empty repos are dropped.
- So the discussion lists only what's new, and those join the cache for next month.

#### Reading

[
  {"type": "text", "text": "An illustrative boundary map; the dots are not real repositories. On the left, a dashed region holds the official SMT-LIB set: smtlib.org benchmark pages, the Zenodo smt-lib community, SMT-LIB/* repositories, and Z3 and its forks. A monthly GitHub search for SMT-LIB topics, .smt2 files and benchmark folders drops up to 200 candidates in the middle. Official ones move into the region and are skipped; an unsure one on the border is kept. Repositories reported in earlier months move to cache memory, and homework, empty or tiny repositories are crossed out. Only the new ones reach the monthly discussion, and then join cache memory."},
  {"type": "table", "caption": "What happens to each candidate (workflow rules)", "columns": ["Candidate", "Outcome"], "rows": [["In the official set", "skipped"], ["Unsure whether official", "kept"], ["Already reported", "skipped (cache memory)"], ["Homework, empty or tiny", "filtered out"], ["New community repository", "listed in the discussion, then cached"]]}
]

#### Visualization

slide-type: data
analytical-intent: hierarchy, flow
narrative-pattern: transformation
techniques: custom:boundary-map, unit-chart
composition: single
animation: morph, progressive-reveal
devices: annotation, direct-labels, highlight, evidence-drill

#### Rank

total: 80.3
scores: thesis 2, arc 3, focus 2, encoding 2, evidence 3, voice 3, memorability 2
fingerprint: 16962e036a8d
rubric: 1
ranked: 2026-12-08
why: Encoding/focus: the boundary map leaves a sparse middle with floating crossed dots and scattered labels, so the sorting flow is hard to follow in the final frame.
fix: slide-patterns sieve/flow archetype: candidates flow left to right through three labelled filters into the discussion; title 'Most found repos are already known; only new ones get reported'.

### Proof checks {#proof-checks}

#### Summary

Band header (proof): agents that produce formal evidence on pull requests with F*, Dafny, Lean and SeaHorn, and one that repairs the F* checker from Pulse CI runs.

#### Keywords

proof, formal verification, fstar, dafny, lean, seahorn

#### Captions

- Now the deepest band: proofs. On a solver?
- Yes: these agents check that changed solver code still means what it should.

### Formal evidence on every PR {#fstar-nfv-audit}

#### Summary

A five-stage gate flow: a pull request touching src/** or fstar/** starts a Copilot agent with F* and no checkout; publishing requires the agent to succeed and threat detection to pass; a custom safe-output job posts artifacts and one PR comment. Nodes link to the YAML lines.

#### Keywords

fstar, formal verification, pull_request_target, safe outputs, threat detection, custom job

#### Captions

- An agent writes F* proofs on every PR?
- On PRs that touch sources, yes, and it states what it didn't cover.
- What stops a bad result from being posted?
- Two gates: the agent must succeed and threat detection must pass.

#### Reading

[
  {"type": "text", "text": "A flow: pull request trigger, Copilot agent with F*, gate one agent succeeded, gate two threat detection, publish-fstar-audit job. The first and last nodes open lines of fstar-nfv-audit.md."}
]

#### Visualization

slide-type: diagram
techniques: flow-diagram
composition: single
animation: progressive-reveal
devices: direct-labels, evidence-drill

#### Rank

total: 84.8
scores: thesis 3, arc 2, focus 3, encoding 2, evidence 3, voice 3, memorability 2
fingerprint: e96e5d9435cf
rubric: 1
ranked: 2026-12-08
why: Clean left-to-right gate flow, but the five stages look alike, so nothing marks the Peak, the coverage-limits promise.
fix: visual-language.md highlight: accent only the two gates and the 'states coverage limits' label at the last step; title 'Two gates stand between F* and your PR'.

### The prover sees the PR only as text {#nfv-pr-review}

#### Summary

Three nested walls keep untrusted PR code from ever running: a read-only nfv-source-context pass, the agent sandbox (no checkout, no tools, 500 turns, 360 minutes), and a pinned, hash-checked Dafny or Lean at the core. One verbatim comment comes out, reporting model refutations rather than confirmed bugs.

#### Keywords

nfv, dafny, lean, sandbox, untrusted, prototype

#### Captions

- Pointing a prover at a stranger's pull request is how you get owned, unless their code never executes.
- So each layer strips it further, and what comes back is a hedged claim about a model, not a bug report.

#### Reading

[
  {"type": "text", "text": "Nested walls around a pinned prover. Outside, a pull request of untrusted code. Wall one, nfv-source-context, reads the changed files as plain text. Wall two, the agent sandbox, has no checkout and no tools, capped at 500 turns and 360 minutes. Wall three is the prover: Dafny 4.11.0 with its bundled Z3 4.12.1, or Lean 4.19.0, both hash-checked. The PR crosses in only as text, then a frozen bundle; nothing from it ever runs. One comment comes out, posted verbatim: model refutations, not confirmed bugs."}
]

#### Visualization

slide-type: diagram
techniques: custom:nested-boundaries
composition: nested
animation: progressive-reveal
devices: direct-labels, evidence-drill, highlight, annotation

#### Rank

total: 77.3
scores: thesis 3, arc 2, focus 2, encoding 2, evidence 3, voice 2, memorability 2
fingerprint: 4294ba6c0a97
rubric: 1
ranked: 2026-12-08
why: Clean nested walls now render and every limit drills to workflow lines, but the bottom third is empty, mono sublabels crowd each ring, and only two captions cover four steps so the Peak ('nothing from the PR ever runs') is never voiced; its 'PR code never runs' message also pre-empts the sea-mlir slide.
fix: visual-language.md mute-context: dim outer walls as each inner ring lands, enlarge the core to fill the empty bottom, and give each step its own caption that names the Peak; title 'Three walls deep, the PR is only text'.

### Never let Z3 verify a build of itself {#sea-mlir-nfv-audit}

#### Summary

Two tracks. The shortcut (build the PR, run its Z3, read a verdict) is struck out twice: the PR build is replaced by the audit track (diff read as text, at most three extracted functions, Clang 18, SeaHorn, sea-mlir), and the PR-built Z3 is swapped for the release Z3 from the pinned v0.9.1 bundle, with Bitwuzla as a second opinion. The verdict is proved, counterexample or inconclusive, and the scope is always PARTIAL.

#### Keywords

seahorn, sea-mlir, clang, release solver, bitwuzla, extracts, partial

#### Captions

- So the prover only sees the PR as text. Why not just build it and check?
- Because the PR might change Z3 itself. Then Z3 would be grading a build of itself.
- So the build is out?
- Out. It lifts at most three functions, compiles them with a fixed Clang, and exports a model.
- And who checks the model?
- The release Z3, pinned. Bitwuzla checks too, and if they disagree, it's inconclusive.

#### Reading

[
  {"type": "text", "text": "Step 1: The shortcut. Build the PR, run the Z3 it produced, read a verdict that proves nothing."},
  {"type": "text", "text": "Step 2: Building the PR is struck out. Instead: the diff read as text, at most three extracted functions, Clang 18, SeaHorn, sea-mlir."},
  {"type": "text", "text": "Step 3: The PR-built Z3 is struck out and swapped for the release Z3 from the pinned v0.9.1 bundle. Bitwuzla re-checks; disagreement means inconclusive."},
  {"type": "text", "text": "Step 4: The verdict: proved, counterexample or inconclusive. The scope is always PARTIAL."}
]

#### Visualization

slide-type: diagram
narrative-pattern: contrast
techniques: flow-diagram, custom:strike-and-swap
composition: juxtaposed
animation: progressive-reveal
devices: highlight, direct-labels, annotation, evidence-drill

#### Rank

total: 90.9
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 2, voice 3, memorability 3
fingerprint: 0c85a70b1624
rubric: 1
ranked: 2026-12-08
why: Strong strike-and-swap contrast, but the orange strike lines cut through the muted labels, the verdict chips plus Bitwuzla crowd the bottom right, and the Show evidence icons are tiny for the ≤ 3 / Clang 18 / v0.9.1 claims.
fix: visual-language.md highlight: keep the strikes short of the labels, stack Bitwuzla under Release Z3 with the verdict chips aligned to its row, and label the evidence drill; keep title 'Never let Z3 verify a build of itself'.

### PARTIAL stays PARTIAL {#pulse-checker-repair}

#### Summary

Three swimlanes trace the repair loop: a completed Pulse run carries ACCEPT (obligation-free) and PARTIAL (coverage debt) verdicts; the read-only agent reads its reports as data and fixes on the trusted base with no admit or new assumptions; a trusted publisher opens one artifact-backed issue for a maintainer; a returning arrow sends the next run back to re-measure, and PARTIAL is stamped not relabelled.

#### Keywords

pulse, fstar, checker, workflow_run, partial, accept, coverage debt, swimlane, repair loop

#### Captions

- A Pulse run comes back green. Does that mean every proof checked?
- Not quite. PARTIAL is non-fatal, so a green run can still carry coverage debt, and the agent looks at those runs too.
- So the agent patches the checker and flips PARTIAL to a pass?
- Never. No admit, no new assumptions, and it isn't allowed to relabel a verdict. It reads the logs as data and proposes a fix.
- Then who ships the fix?
- A trusted publisher files one issue with the patch and evidence. A maintainer takes it from there, and only the next run can say ACCEPT.

#### Reading

[
  {"type": "text", "text": "Lane 1, Pulse CI: a regression run completes, on every run even when green, and after failed builds. Its verdicts are ACCEPT, obligation-free, and PARTIAL n, coverage debt that still exits non-fatally."},
  {"type": "text", "text": "Lane 2, repair agent (read-only, 180-minute timeout): reads reports and logs as untrusted data, never runs them; fixes on the trusted base with no admit, new assume or axioms; status is verified, incomplete or no-fix."},
  {"type": "text", "text": "Lane 3, maintainer: a trusted publisher uploads patch and evidence for 30 days and opens one artifact-backed issue, which a maintainer can assign to Copilot."},
  {"type": "text", "text": "A returning arrow: the merged fstar change rebuilds and the next run re-measures. PARTIAL is stamped NOT RELABELLED: only a fresh run can earn ACCEPT."}
]

#### Visualization

slide-type: diagram
analytical-intent: flow
techniques: swimlane
composition: single
animation: progressive-reveal
devices: direct-labels, annotation, highlight, evidence-drill

#### Rank

total: 90.9
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 2, voice 3, memorability 3
fingerprint: 7ed1dc6ae16d
rubric: 1
ranked: 2026-12-08
why: Dense swimlanes with many mono sublabels per step; the 180-minute and 30-day limits have no visible source.
fix: visual-language.md mute-context: dim the finished lanes when the NOT RELABELLED stamp lands and add an evidence-drill to the YAML; title 'A green run can still owe proofs, and PARTIAL stays PARTIAL'.

### Community {#community}

#### Summary

Band header (community): agents that triage the issue backlog, draft release notes, track research and suggest new agents, plus the cadence of all 18.

#### Keywords

community, issues, release notes, research, cadence

#### Captions

- Last band: the community. Are these agents public-facing?
- Yes, so they're the most carefully capped.

### Twenty notes at most, and silence must be declared {#issue-backlog-processor}

#### Summary

A batch of 30 open issues, the most the agent reads per run every two days; speech bubbles land on at most 20 of them (add-comment max: 20), so at least 10 of every batch get no note; the whole batch rolls up into one [Issue Backlog] discussion that closes the previous one; the peak shows the only two ways a run may end, create-discussion or noop, with exiting silently crossed out.

#### Keywords

issues, backlog, triage, add-comment, discussion, noop, cap, close-older-discussions

#### Captions

- Every two days it picks up thirty open issues. How many get an answer?
- Twenty at most. The cap means a third of every batch hears nothing, which keeps inboxes quiet.
- So where does the rest of what it learns go?
- Into one backlog discussion for maintainers, and the previous one closes, so there's only ever one to read.
- And a run that finds nothing worth saying?
- It still has to say so. A run ends in a discussion or a noop; walking away silently isn't an exit.

#### Reading

[
  {"type": "text", "text": "Step 1: a grid of 30 issue tiles, one run's batch: up to 30 open issues every 2 days."},
  {"type": "text", "text": "Step 2: speech bubbles appear on 20 tiles and the other 10 fade: at most 20 notes, so at least 10 of every 30 get none. Config limits, not a recorded run."},
  {"type": "text", "text": "Step 3: the batch flows into one discussion, [Issue Backlog] Backlog Analysis - [Date], with sections Recommended for closure, Duplicates / merge candidates, Suggested fixes, Needs more information and Notable issues; close-older-discussions closes the previous report."},
  {"type": "text", "text": "Step 4: two exits, create-discussion (findings posted) and noop (nothing to report); a third, exit silently, is crossed out. Quote: You MUST call either create-discussion or noop before finishing."}
]

#### Visualization

slide-type: data
analytical-intent: part-to-whole, flow
narrative-pattern: accumulation, reveal
techniques: unit-chart, custom:two-exits
composition: single
animation: progressive-reveal
devices: highlight, direct-labels, annotation, evidence-drill

#### Rank

total: 86.4
scores: thesis 3, arc 2, focus 2, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: ae3b13fc4916
rubric: 1
ranked: 2026-12-08
why: Last step is dense: unit grid, discussion card, two-exit chips, quote and three drill chips compete, and the grid's bubbles are brighter than the noop Peak.
fix: visual-language 'highlight + mute': at the Peak dim the grid and discussion card so only the create-discussion / noop / crossed-out exit row carries accent; keep title 'Twenty notes at most, and silence must be declared'

### Commits in, a release-notes draft out {#release-notes-updater}

#### Notes

illustrative

#### Summary

A flow: scripts/VERSION.txt, the commits since the last release tag (counted with git log) and RELEASE_NOTES.md merge into a read-only Copilot agent; real commit subjects become house-style bullets with pull request links in an illustrative [Release Notes] discussion, while a dependency bump is left out; a maintainer applies the draft to RELEASE_NOTES.md, which styles the next one.

#### Keywords

release notes, version, changelog, weekly, discussion, commits

#### Captions

- Release notes usually get written in a rush, right before a tag. What if a draft were already waiting?
- Every week the agent reads three things: the next version, the last release, and every commit since.
- Terse commit subjects come out as bullets in the file's own voice, each linked to its pull request, and the build noise stays out.
- So does it ever edit the release notes?
- Never. It can only post the discussion; a maintainer pastes it in, and that edit teaches next week's draft.

#### Reading

[
  {"type": "table", "caption": "Inputs the agent reads, at commit 477eea1", "columns": ["Source", "Value", "Used for"], "rows": [["scripts/VERSION.txt", "5.5.0.0", "the version heading"], ["git log --no-merges z3-5.5.0..477eea1", "32 commits, Dec 4 to 8, 2026 (measured)", "the content"], ["RELEASE_NOTES.md", "opens with Version 5.5.0", "the last release and the house style"]]},
  {"type": "code", "text": "[Release Notes] discussion (illustrative)\nVersion X.Y.Z\n==============\n- Drop the objectives of the last optimization on pop, fixes #12003, https://github.com/Z3Prover/z3/pull/12011\n- Opt-in alpha-equivalent quantifier interning, fixes #11906, https://github.com/Z3Prover/z3/pull/11916\n(left out: Bump pypa/gh-action-pypi-publish, a build tweak)"},
  {"type": "text", "text": "The agent can only post the discussion; a maintainer applies it to RELEASE_NOTES.md, which sets the style of the next draft."}
]

#### Visualization

slide-type: data
analytical-intent: flow
narrative-pattern: transformation, journey
techniques: flow-diagram, unit-chart
composition: single
animation: progressive-reveal
devices: highlight, annotation, evidence-drill

#### Rank

total: 80.3
scores: thesis 2, arc 2, focus 2, encoding 3, evidence 3, voice 3, memorability 2
fingerprint: dffe8dfb850c
rubric: 1
ranked: 2026-12-08
why: Heading describes the mechanism rather than a finding; the point (house style, build noise left out, maintainer loop) sits in the subtitle and callouts.
fix: data-stories §8 'input → output' kept; promote the finding into the action title, e.g. 'Terse commits become house-style notes; a maintainer still pastes them in', and mute the three input cards once the draft lands

### Proofs on every PR, and an agent that proposes agents weekly {#agent-cadence}

#### Summary

All 18 agentic workflows by what wakes them: six on events (proof checks on every pull request, two after CI, one when called) and twelve on a clock, placed on a log scale of time between runs from every 12 hours to monthly. The Peak is workflow-suggestion-agent, which proposes new agents for Z3 every week.

#### Keywords

cadence, schedule, triggers, log scale, workflow suggestions, strip plot

#### Captions

- That's a lot of agents. When do they actually run?
- Six don't keep time at all. Proof checks wake on every pull request, two wait for CI, one waits to be called.
- And the other twelve?
- On a clock. Every twelve hours, daily, every two days, then the gaps widen: weekly, monthly.
- What's the one lit up in the weekly row?
- My favourite: an agent whose job is suggesting new agents. Once a week it posts ideas, and a maintainer picks what to build.

#### Reading

[
  {"type": "table", "caption": "The 18 agentic workflows by trigger (schedule, not measured data)", "columns": ["When", "Runs per 30 days", "Workflows"], "rows": [["Every PR", "on event", "fstar-nfv-audit, nfv-pr-review, sea-mlir-nfv-audit"], ["After CI", "on event", "memory-safety-report, pulse-checker-repair"], ["When called", "on event", "nfv-source-context"], ["Every 12 h", "about 60", "compare-stats-anomaly-reporter"], ["Daily", "about 30", "code-simplifier, code-conventions-analyzer, api-coherence-checker"], ["Every 2 days", "about 15", "issue-backlog-processor"], ["Weekly", "about 4", "workflow-suggestion-agent (highlighted: proposes new agents), csa-analysis, a3-python, tactic-to-simplifier, release-notes-updater"], ["Monthly", "1", "smtlib-benchmark-finder, academic-citation-tracker"]]}
]

#### Visualization

slide-type: data
analytical-intent: temporal, distribution
narrative-pattern: rhythm, overview-to-detail
techniques: strip-plot, timeline
composition: single
animation: progressive-reveal
devices: highlight, annotation, direct-labels

#### Rank

total: 74.2
scores: thesis 2, arc 2, focus 2, encoding 2, evidence 3, voice 3, memorability 2
fingerprint: 3c2b4da11b67
rubric: 1
ranked: 2026-12-08
why: Compound title carries two messages; only the vertical axis encodes frequency, horizontal placement is a name list, and 18 labels make a dense last step.
fix: visual-language 'strip plot on a log-frequency axis' with dots sized/placed on the axis and names on hover; one-message title 'One agent's weekly job is proposing new agents'

### Agents propose. Maintainers decide. {#finale}

#### Summary

A callback recap: the four agent jobs from the role reversal (code quality 4, bug hunting 5, proof checks 5, community 4: 18 agents) each hand over what their band showed: a pull request that expires after a day, issue #10704 (two crashes, one root cause), a PR comment where PARTIAL stays PARTIAL, a discussion or a declared noop. The shortcut, a push straight to Z3's branch, is struck (0 of 18 may push; 17 report, 1 may open a PR). The Peak: every proposal converges on one maintainer gate, the only arrow into master, and the question "Who checks Z3?" becomes "Agents propose. Maintainers decide."

#### Keywords

finale, recap, callback, safe outputs, maintainers, agents propose, human gate

#### Captions

- So, who checks Z3? The same four jobs we flipped earlier: eighteen agents.
- And what do they actually hand over?
- What each band showed: a pull request that expires in a day, one issue for two crashes, a proof comment that keeps PARTIAL as PARTIAL, a discussion or a declared noop.
- Couldn't one just push the fix?
- None can. Zero of eighteen may push; seventeen only report, one may open a pull request.
- So where does it all go?
- Through one person. Every proposal lands on a maintainer, the only way into master. Agents propose; maintainers decide.
- Where can people look?
- The Z3 repository, under .github/workflows.

#### Reading

[
  {"type": "text", "text": "Step 1: Who checks Z3? Four job tiles: code quality 4 agents, bug hunting 5, proof checks 5, community 4, 18 agents in all; Z3's master branch waits on the right."},
  {"type": "text", "text": "Step 2: each job hands over one proposal: a pull request that expires after a day, issue #10704 (two crashes, one root cause), a PR comment where PARTIAL stays PARTIAL, a discussion or a declared noop."},
  {"type": "text", "text": "Step 3: a dashed shortcut from the proposals straight to Z3 is crossed out: push to a branch, 0 of 18; 17 report, 1 may open a PR."},
  {"type": "text", "text": "Step 4, the Peak: all four proposals converge on one maintainer, who reviews and merges or not; only that arrow reaches Z3 master. The title becomes: Agents propose. Maintainers decide."},
  {"type": "text", "text": "Step 5: Show evidence opens the code-simplifier safe output (create-pull-request, expires: 1d) beside a link to github.com/Z3Prover/z3 .github/workflows."}
]

#### Visualization

slide-type: diagram
analytical-intent: flow, part-to-whole
narrative-pattern: accumulation, reveal
techniques: flow-diagram, illustration
composition: single
animation: progressive-reveal, staged-transition
devices: predict-reveal, highlight, direct-labels, evidence-drill

#### Rank

total: 90.9
scores: thesis 3, arc 3, focus 2, encoding 3, evidence 2, voice 3, memorability 3
fingerprint: 5f0eef7c5979
rubric: 1
ranked: 2026-12-08
why: Eight boxes plus the push arc and gate make a busy last step; the 0-of-18 / 17-report counts have no visible source beyond one drill icon.
fix: slide-patterns 'callback recap' kept; label the counts 'from each workflow's safe-outputs' next to 'Push to a branch: 0 of 18' and mute the role column after step 2; title 'Agents propose. Maintainers decide.'
