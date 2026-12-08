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

total: 82.5
scores: thesis 3, arc 2, focus 3, encoding 2, evidence -, voice 3, memorability 2
fingerprint: 659560cc4507
rubric: 1
ranked: 2026-12-08
fix: Code ↔ consequence split: add a third step that flips one assert to show unsat with its core highlighted; title 'Z3 answers sat with a witness, or unsat with a proof'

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

total: 49.1
scores: thesis 2, arc 1, focus 2, encoding 1, evidence -, voice 2, memorability 1
fingerprint: f9593ec87296
rubric: 1
ranked: 2026-12-08
why: Static grid of eight equal cards lists theories but never shows them mixing in one query; interchangeable with the bindings slide
fix: Transform pipeline: step one real query that combines bit-vectors, arrays and strings, lighting each theory card as its term appears; title 'One formula, three theories, one answer'

### Call it from your language {#z3-everywhere}

#### Summary

The languages Z3 can be called from: C, C++, Python, .NET, Java, JavaScript, OCaml, Go and Julia.

#### Keywords

bindings, api, python, java, dotnet, javascript, ocaml, go, julia

#### Captions

- Do I need to write SMT-LIB by hand?
- No: Z3 has bindings for nine languages, from C to Julia, so you call it from your own code.

#### Reading

[
  {"type": "text", "text": "A row of language names: C, C++, Python, .NET, Java, JavaScript, OCaml, Go and Julia."}
]

#### Rank

total: 57.6
scores: thesis 2, arc 2, focus 2, encoding 1, evidence 2, voice 1, memorability 2
fingerprint: e8e94d7ba3b4
rubric: 1
ranked: 2026-12-08
why: Captions stop at 'nine languages' and skip the peak 'bugs travel far'; chips and text cards don't draw the fan-out
fix: Router / hub fan-out with travelling packets: C API hub → nine bindings → verifiers, then send one red 'wrong answer' packet outward; title 'One bug in the core becomes a wrong verdict in every language'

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

total: 43.9
scores: thesis 2, arc 1, focus 1, encoding 1, evidence -, voice 2, memorability 1
fingerprint: 3de47bea42fc
rubric: 1
ranked: 2026-12-08
why: Two competing messages (Optimize and tactics) on static code cards with no step or visual showing why 'best' differs from 'any'
fix: Predict, then reveal: plot the feasible triangle x+y≤10, show an arbitrary sat point, then slide the 3x+2y objective line to the (10,0) corner; move tactics elsewhere; title 'Optimize climbs from any answer to the best one'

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

total: 42.4
scores: thesis 2, arc 0, focus 2, encoding 1, evidence 2, voice 1, memorability 1
fingerprint: c2e8cd79d311
rubric: 1
ranked: 2026-12-08
why: Static row of four big-number cards with no build or Peak; 'small team' is claimed but no team size is shown, and captions recite the numbers.
fix: Rescaled big number recipe: show ~796k lines, then step to a lines-per-maintainer ratio against the core maintainer count. Title: 'Each maintainer owns ~200k lines of prover'

### Three jobs nobody has time for {#z3-pain-points}

#### Summary

Three cards revealed in turn naming maintenance jobs that are easy to postpone: keeping code clean, hunting bugs and checking proofs.

#### Keywords

maintenance, pain points, code quality, bugs, proofs

#### Captions

- So what slips first?
- Cleanup, bug hunting, and proof checking: important, never urgent.

#### Reading

[
  {"type": "text", "text": "Three cards, one per job that tends to slip: code quality, bug hunting and proof checks."}
]

#### Rank

total: 63.2
scores: thesis 3, arc 2, focus 2, encoding 1, evidence -, voice 2, memorability 1
fingerprint: 4844c427a229
rubric: 1
ranked: 2026-12-08
why: Three text cards carry the message; nothing visual shows backlog growth or drift, so it reads like a generic chores list.
fix: Threshold story or a stepped timeline: unread sanitizer, analyzer and benchmark reports pile above a 'read' line as each card is revealed. Title: 'Reports pile up faster than maintainers can read them'

### 18 agents, only one may open a PR {#agent-inventory}

#### Summary

A unit chart of the 18 agentic workflows: the tiles regroup into four jobs (code quality, bug hunting, proof checks, community), then show what each may write; only code-simplifier can open a pull request, the rest report through issues, discussions, comments or artifacts.

#### Keywords

inventory, workflows, safe outputs, pull request, code quality, bug hunting, proof checks, community, unit chart

#### Captions

- How many agents are watching Z3?
- Eighteen. Sorted by job: code quality, bug hunting, proof checks and community.
- And how many of them can change the code?
- Just one, code-simplifier, and only by opening a pull request. The other seventeen write reports.

#### Reading

[
  {"type": "table", "caption": "Agentic workflows in .github/workflows by job and permitted write (safe outputs at commit 477eea1)", "columns": ["Job", "Workflow", "May write"], "rows": [["Code quality", "code-conventions-analyzer", "issue, discussion"], ["Code quality", "tactic-to-simplifier", "issue"], ["Code quality", "api-coherence-checker", "discussion"], ["Code quality", "code-simplifier", "pull request"], ["Bug hunting", "memory-safety-report", "issue"], ["Bug hunting", "csa-analysis", "discussion"], ["Bug hunting", "a3-python", "issue"], ["Bug hunting", "compare-stats-anomaly-reporter", "discussion"], ["Bug hunting", "smtlib-benchmark-finder", "discussion"], ["Proof checks", "fstar-nfv-audit", "PR comment, artifact"], ["Proof checks", "sea-mlir-nfv-audit", "PR comment, artifact"], ["Proof checks", "nfv-pr-review", "PR comment"], ["Proof checks", "nfv-source-context", "artifact only"], ["Proof checks", "pulse-checker-repair", "issue, artifact"], ["Community", "issue-backlog-processor", "discussion, comment"], ["Community", "release-notes-updater", "discussion"], ["Community", "academic-citation-tracker", "discussion"], ["Community", "workflow-suggestion-agent", "discussion"]]},
  {"type": "text", "text": "Only code-simplifier declares create-pull-request; no workflow may push to a branch."}
]

#### Visualization

slide-type: data
analytical-intent: part-to-whole, comparison
narrative-pattern: transformation, anomaly
techniques: unit-chart
composition: single
animation: morph, progressive-reveal
devices: highlight, direct-labels, annotation

#### Rank

total: 47
scores: thesis 2, arc 0, focus 1, encoding 2, evidence 2, voice 2, memorability 1
fingerprint: 9d28db886865
rubric: 1
ranked: 2026-12-08
why: 118 words appear at once in a static four-column table, and the heading is a count rather than a finding.
fix: Drillable unit chart by question: show 18 cells, then group them into four jobs step by step and accent the single workflow that writes code. Title: '18 agents, and only one may write code'

### Agents ask, the solver checks {#inspire}

#### Summary

A concept slide: a field of tiles mixing check and shield icons with sat, unsat, for-all and exists glyphs, standing for agents that propose and checks that verify.

#### Keywords

concept, inspiration, agents, solver, verification

#### Captions

- Before the details, one idea: what do these agents have in common?
- They propose; something stricter checks. Sometimes that's a person, sometimes it's a proof.

#### Reading

[
  {"type": "text", "text": "A tiled pattern of check, shield, issue and pull request icons mixed with the words sat and unsat and the symbols for-all and exists."}
]

#### Visualization

slide-type: concept
techniques: illustration
composition: single
animation: ambient

#### Rank

total: 68.4
scores: thesis 2, arc 1, focus 3, encoding 2, evidence -, voice 2, memorability 3
fingerprint: 96191715f08b
rubric: 1
ranked: 2026-12-08
why: Single static beat: the question lands but no step answers it, and the tile mosaic shows no proposer-to-checker relationship.
fix: Physical metaphor on canvas: agent tiles propose, check and shield tiles flip to verify them, then the camera turns to Z3 itself. Title: 'Agents propose, proofs check — who checks Z3?'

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

total: 93.9
scores: thesis 3, arc 3, focus 3, encoding 3, evidence 3, voice 2, memorability 2
fingerprint: caddda48fa25
rubric: 1
ranked: 2026-12-08
fix: Swimlane hand-off loop: colour only the single write path (safe output → human gate) and fix the 'skipped while a its' typo; title 'The agent's only write is a pull request a person must merge'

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

total: 51.5
scores: thesis 2, arc 1, focus 2, encoding 1, evidence 2, voice 2, memorability 1
fingerprint: 127317d8b2f4
rubric: 1
ranked: 2026-12-08
why: Static checklist beside two cards; nothing shows the many-findings-to-one-issue funnel the captions describe.
fix: Transform pipeline with progressive-reveal: checklist findings flow in, one survives as the issue, the rest drop into the discussion; title 'Five checks a day, only one becomes an issue'

### Old layer, new layer, one weekly diff {#tactic-to-simplifier}

#### Summary

Two cards contrast tactics (goal-based, ADD_TACTIC) with simplifiers (expression-based, ADD_SIMPLIFIER); a code block then shows the dependent_expr_state_tactic wrapper the agent proposes, from propagate_values2.

#### Keywords

tactics, simplifiers, dependent_expr_state_tactic, migration, propagate_values

#### Captions

- Z3 has tactics and simplifiers. What's the difference?
- Tactics work on whole goals; simplifiers on single expressions, and they're newer.
- So the agent migrates them?
- It proposes one wrapper at a time, as an issue.

#### Reading

[
  {"type": "text", "text": "Two cards: tactic, works on whole goals; simplifier, works on one expression."},
  {"type": "code", "text": "return alloc(dependent_expr_state_tactic, m, p, [](auto& m, auto& p, auto &s) { return alloc(propagate_values, m, p, s); });"}
]

#### Visualization

slide-type: code
techniques: code-listing
composition: juxtaposed
animation: progressive-reveal
devices: direct-labels

#### Rank

total: 57.6
scores: thesis 1, arc 2, focus 2, encoding 2, evidence 2, voice 2, memorability 1
fingerprint: f7e48759a5ef
rubric: 1
ranked: 2026-12-08
why: Heading is a label-like triad; the finding (a one-line wrapper migrates a tactic) only lands in the code block.
fix: Code ↔ consequence split: highlight the wrapper line and show the tactic moving onto the simplifier layer; title 'One wrapper line moves a tactic onto the simplifier layer'

### Same feature, eight bindings {#api-coherence-checker}

#### Notes

illustrative

#### Summary

An illustrative grid of four placeholder features across eight bindings (Java, .NET, C++, Python, JS, OCaml, Go, Rust) with dashed gap cells, showing the shape of the agent's daily discussion.

#### Keywords

api coherence, bindings, rust, python, java, gaps, discussion

#### Captions

- Nine languages call Z3. Do they all expose the same API?
- Not quite. Daily, the agent compares a few APIs and lists the gaps.
- Are these real gaps on the slide?
- No, the grid is illustrative; the real list lives in the discussion.

#### Reading

[
  {"type": "table", "caption": "Illustrative coherence grid (not real report data)", "columns": ["API", "Java", ".NET", "C++", "Python", "JS", "OCaml", "Go", "Rust"], "rows": [["Feature A", "yes", "yes", "yes", "yes", "yes", "yes", "yes", "yes"], ["Feature B", "yes", "yes", "yes", "yes", "gap", "yes", "yes", "gap"], ["Feature C", "yes", "yes", "yes", "yes", "yes", "yes", "gap", "yes"], ["Feature D", "yes", "gap", "yes", "yes", "yes", "yes", "yes", "yes"]]}
]

#### Visualization

slide-type: data
analytical-intent: comparison
narrative-pattern: contrast
techniques: heatmap
composition: single
animation: none
devices: highlight

#### Rank

total: 57.6
scores: thesis 1, arc 1, focus 2, encoding 2, evidence 2, voice 3, memorability 2
fingerprint: f85dd56f6761
rubric: 1
ranked: 2026-12-08
why: Topic title and static grid: no step reveals the gaps, so the peak arrives all at once.
fix: Heatmap with progressive-reveal (all ticks first, then gaps pop in the accent hue); title 'Eight bindings drift apart; the agent lists the gaps daily'

### Bug hunting {#bug-hunting}

#### Summary

Band header (bugs): agents that read sanitizer logs, run static analyzers, triage tool output, watch benchmarks and look for new test inputs.

#### Keywords

bug hunting, sanitizers, static analysis, benchmarks

#### Captions

- Next band: bug hunting. Do the agents find bugs themselves?
- Mostly they run or read tools, then decide what's worth a person's time.

### CI finds it, an agent explains it {#memory-safety-report}

#### Summary

A four-stage flow: the Memory Safety Analysis CI workflow completes on master, workflow_run starts a Copilot agent that reads ASan and UBSan logs, and a safe output files at most one labelled issue. Nodes link to the YAML lines.

#### Keywords

memory safety, asan, ubsan, workflow_run, issue, sanitizers

#### Captions

- Sanitizers already run in CI. What does the agent add?
- It starts when that run finishes, reads the logs, and writes one readable issue, at most.

#### Reading

[
  {"type": "text", "text": "A flow: Memory Safety Analysis CI, workflow_run trigger, Copilot agent, one issue. The trigger and issue nodes open lines of memory-safety-report.md."}
]

#### Visualization

slide-type: diagram
techniques: flow-diagram
composition: single
animation: progressive-reveal
devices: direct-labels, evidence-drill

#### Rank

total: 74.2
scores: thesis 3, arc 2, focus 3, encoding 2, evidence 2, voice 2, memorability 1
fingerprint: 46fa5e02b6ec
rubric: 1
ranked: 2026-12-08
why: Same four-node pipeline as every other workflow slide; nothing shows what the agent adds over raw sanitizer logs.
fix: Code ↔ consequence split: raw ASan log on the left morphs into the one-paragraph issue on the right as the Peak; title 'Sanitizers shout in logs; the agent files one issue you can read'.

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

total: 45.5
scores: thesis 1, arc 1, focus 2, encoding 1, evidence 2, voice 2, memorability 1
fingerprint: a4e55b4150f4
rubric: 1
ranked: 2026-12-08
why: Topic-like title over a command listing; the visual is a code dump with no consequence or peak.
fix: Transform pipeline (scan-build → HTML report → discussion grouped by checker), fallback as a branch; title 'Three hours of scan-build nobody waits for, distilled into findings by checker'.

### Tool output in, triage out {#a3-python}

#### Notes

illustrative

#### Summary

A narrowing funnel with illustrative widths: a3-python scans the Python bindings, the agent reads each finding, keeps likely true positives and files one issue only if several are found.

#### Keywords

a3-python, python, triage, false positives, funnel, issue

#### Captions

- Analyzers are noisy. Doesn't that flood the tracker?
- Not here: the agent keeps likely true positives, and files an issue only when there are several.

#### Reading

[
  {"type": "text", "text": "A funnel narrowing in four steps: a3 scans the bindings; the agent reads findings; keeps likely true positives; files one issue only if several. Widths are illustrative."}
]

#### Visualization

slide-type: diagram
techniques: funnel
composition: single
animation: progressive-reveal
devices: direct-labels

#### Rank

total: 65.2
scores: thesis 2, arc 2, focus 2, encoding 2, evidence 1, voice 3, memorability 2
fingerprint: cff3139c37e2
rubric: 1
ranked: 2026-12-08
why: Funnel widths are illustrative but carry no visible 'illustrative' label, and the last label overflows its bar.
fix: §8 funnel recipe with a visible 'illustrative widths' tag (or real counts from a run) and fix the overflow; title 'The agent throws away the noise before it reaches the tracker'.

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

total: 36.4
scores: thesis 2, arc 1, focus 1, encoding 0, evidence 1, voice 2, memorability 1
fingerprint: 64fa2b1c6e6e
rubric: 1
ranked: 2026-12-08
why: Timeline SVG does not render in the capture: axis ticks and window labels collapse into one line of text, so the overlap is never seen.
fix: Stepped timeline with three overlapping 30 h bars on a 12 h tick axis, highlight the shared region as Peak, label as schedule not data; title 'Each 30-hour look-back overlaps the last, so no failure slips between runs'.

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

total: 51.5
scores: thesis 3, arc 0, focus 2, encoding 1, evidence 2, voice 2, memorability 1
fingerprint: 27722d09416f
rubric: 1
ranked: 2026-12-08
why: Static three-card fact list with no steps and mostly empty cards; nothing builds or lands a peak.
fix: Boundary map with travelling packets: known SMT-LIB set as a muted region, community collections arrive outside it and only new ones reach the discussion; title 'New bugs hide in inputs nobody has run yet'.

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

total: 78.8
scores: thesis 2, arc 2, focus 3, encoding 2, evidence 3, voice 3, memorability 2
fingerprint: e96e5d9435cf
rubric: 1
ranked: 2026-12-08
fix: Transform pipeline archetype with a red-stamp on the gate that blocks a failed audit; title: 'No F* audit is posted until two gates pass'

### A prover inside a sandbox {#nfv-pr-review}

#### Summary

Three nested boundaries: the read-only nfv-source-context session, the agent sandbox driven by sandbox_driver.py (500 turns, 360 minutes), and pinned Dafny or Lean 4.19.0 at the core.

#### Keywords

nfv, dafny, lean, sandbox, workflow_call, prototype

#### Captions

- Running provers on untrusted PR code sounds risky.
- So it's layered: a read-only context pass, a sandbox, then pinned provers inside.

#### Reading

[
  {"type": "text", "text": "Three nested rings: outer, nfv-source-context, a read-only workflow_call session; middle, the agent sandbox with up to 500 turns and 360 minutes; inner, pinned Dafny or Lean 4.19.0."}
]

#### Visualization

slide-type: diagram
techniques: custom:nested-boundaries
composition: nested
animation: progressive-reveal
devices: direct-labels

#### Rank

total: 56.1
scores: thesis 2, arc 1, focus 1, encoding 2, evidence 2, voice 2, memorability 2
fingerprint: 57b4e00b5284
rubric: 1
ranked: 2026-12-08
why: Nested boxes render cramped and overlapping with a large empty top band; two steps give no build to a peak
fix: Boundary map with travelling packets: reveal context → sandbox → pinned provers one ring per step, packet of PR code stopping at each wall; title: 'Untrusted PR code meets the prover three walls deep'

### Compile an extract, never the PR {#sea-mlir-nfv-audit}

#### Summary

A toolchain of chips (C/C++ extract, Clang 18, SeaHorn, sea-mlir, verdict) and three rules: only isolated extracts, the bundled release solver rather than a PR-built Z3, and verdicts labelled proved, counterexample or inconclusive.

#### Keywords

seahorn, sea-mlir, clang, counterexample, extracts, trusted solver

#### Captions

- Why not just build the PR and check it?
- Because then you'd verify a solver with itself. It compiles small extracts and uses the release solver.

#### Reading

[
  {"type": "text", "text": "Toolchain: C/C++ extract, Clang 18, SeaHorn, sea-mlir, verdict. Rules: isolated extracts only; trusted release solver; verdict proved, counterexample or inconclusive."}
]

#### Rank

total: 69.7
scores: thesis 3, arc 1, focus 2, encoding 2, evidence 2, voice 3, memorability 2
fingerprint: ee17f8952ad5
rubric: 1
ranked: 2026-12-08
why: Single static step; the caption's peak ('verifying a solver with itself') never appears on the slide
fix: Side-by-side race / strike-out: strike 'PR-built Z3' and 'whole PR file', then light the extract pipeline; title: 'Never verify a solver with itself'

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

total: 54.4
scores: thesis 3, arc 2, focus 1, encoding 0, evidence -, voice 2, memorability 2
fingerprint: c47823eed493
rubric: 1
ranked: 2026-12-08
why: The cycle diagram renders as one run-on text line (labels collapsed, no nodes or arrows), so the loop is invisible
fix: Swimlane hand-off loop / cycle-diagram with four positioned nodes and a returning arrow, PARTIAL badge stamped at peak; title: 'PARTIAL stays PARTIAL: the loop never relabels debt as a pass'

### Community {#community}

#### Summary

Band header (community): agents that triage the issue backlog, draft release notes, track research and suggest new agents, plus the cadence of all 18.

#### Keywords

community, issues, release notes, research, cadence

#### Captions

- Last band: the community. Are these agents public-facing?
- Yes, so they're the most carefully capped.

### Read the backlog, answer in place {#issue-backlog-processor}

#### Summary

A big number, at most 20 comments per run, beside the [Issue Backlog] discussion output; then a quoted rule from the prompt that every run must end with create-discussion or noop.

#### Keywords

issues, backlog, triage, add-comment, discussion, noop

#### Captions

- Every two days it reads open issues. How chatty is it?
- At most twenty comments a run, plus one summary discussion.
- And if it finds nothing?
- It must still say so: every run ends with a discussion or a noop.

#### Reading

[
  {"type": "text", "text": "At most 20 comments per run. Output: an [Issue Backlog] discussion. Rule: You MUST call either create-discussion or noop before finishing."}
]

#### Rank

total: 57.6
scores: thesis 2, arc 2, focus 2, encoding 1, evidence 2, voice 2, memorability 1
fingerprint: ce09586a9d2d
rubric: 1
ranked: 2026-12-08
why: Encoding: a big number beside two text cards; nothing visual shows the issue→comment/discussion flow or the noop rule; looks like the other workflow cards in the band.
fix: Transform pipeline (slide-patterns) with a unit chart of open issues fanning to ≤20 comments + one discussion, noop as a dashed exit; title: 'Twenty notes at most, and silence must be declared'.

### A first draft, every week {#release-notes-updater}

#### Notes

illustrative

#### Summary

Three sources the agent reads (scripts/VERSION.txt, RELEASE_NOTES.md, changes since the last release) beside an illustrative draft shape posted as a [Release Notes] discussion.

#### Keywords

release notes, version, changelog, weekly, discussion

#### Captions

- Who writes release notes?
- A person, but the agent keeps a weekly draft in the file's own style.

#### Reading

[
  {"type": "text", "text": "Reads: VERSION.txt, RELEASE_NOTES.md, changes since the last release."},
  {"type": "code", "text": "Illustrative draft: Version 4.x.y, with sections for new features, bug fixes and performance."}
]

#### Rank

total: 51.5
scores: thesis 2, arc 1, focus 2, encoding 1, evidence 2, voice 2, memorability 1
fingerprint: 552cbb7d4253
rubric: 1
ranked: 2026-12-08
why: Arc/encoding: a static two-box list→template with no build or Peak; the draft is a placeholder skeleton so nothing surprising lands.
fix: Code ↔ consequence split: step from the three sources to a real excerpt of a past draft beside the human-edited final; title: 'The agent drafts the notes, a maintainer signs them'.

### 18 agents, eight rhythms {#agent-cadence}

#### Summary

All 18 agentic workflows grouped by trigger: every PR (3), after CI (2), when called (1), every 12 hours (1), daily (3), every 2 days (1), weekly (5), monthly (2); academic-citation-tracker and workflow-suggestion-agent are highlighted.

#### Keywords

cadence, schedule, triggers, academic citations, workflow suggestions

#### Captions

- When do all these agents run?
- Proof checks on every PR, others daily to monthly. Even new agents get suggested weekly, by an agent.

#### Reading

[
  {"type": "table", "caption": "The 18 agentic workflows by trigger", "columns": ["When", "Workflows"], "rows": [["Every PR", "fstar-nfv-audit, nfv-pr-review, sea-mlir-nfv-audit"], ["After CI", "memory-safety-report, pulse-checker-repair"], ["When called", "nfv-source-context"], ["Every 12 h", "compare-stats-anomaly-reporter"], ["Daily", "code-simplifier, code-conventions-analyzer, api-coherence-checker"], ["Every 2 days", "issue-backlog-processor"], ["Weekly", "csa-analysis, a3-python, tactic-to-simplifier, release-notes-updater, workflow-suggestion-agent"], ["Monthly", "smtlib-benchmark-finder, academic-citation-tracker"]]}
]

#### Visualization

slide-type: data
analytical-intent: temporal
narrative-pattern: overview-to-detail
techniques: table
composition: single
animation: progressive-reveal
devices: highlight

#### Rank

total: 54.5
scores: thesis 1, arc 1, focus 2, encoding 2, evidence 2, voice 2, memorability 2
fingerprint: a78d590a599b
rubric: 1
ranked: 2026-12-08
why: Thesis: '18 agents, eight rhythms' is a counted label, not a finding; the caption's point (an agent suggests new agents weekly) never appears on the slide, and the one-step reveal has no Peak.
fix: Stepped timeline (slide-patterns) on a log-time axis, PR-triggered proof checks first, then highlight workflow-suggestion-agent as the Peak; title: 'Proofs run on every PR; the rest keep a calendar'.

### Who checks Z3? Agents propose. Maintainers decide. {#finale}

#### Summary

The recap: agents that simplify, hunt bugs, check proofs and inform the community; read-only agents, safe outputs and a human at every merge; a link to the workflows folder.

#### Keywords

finale, recap, safe outputs, maintainers, agents propose

#### Captions

- So, who checks the checker?
- Agents propose: code, issues, proofs. Maintainers decide.
- Thanks! Where can people look?
- In the Z3 repository, under .github/workflows.

#### Rank

total: 68.4
scores: thesis 3, arc 1, focus 3, encoding 1, evidence -, voice 3, memorability 2
fingerprint: a04688d45ef6
rubric: 1
ranked: 2026-12-08
why: Arc/encoding: a static text recap; the four verbs and three safeguards are chips and a sentence rather than a callback to visuals the audience already saw.
fix: Static figure + fact list callback: four mini thumbnails (simplify/hunt/check/inform) converging on a human merge gate; keep title 'Who checks Z3? Agents propose. Maintainers decide.'
