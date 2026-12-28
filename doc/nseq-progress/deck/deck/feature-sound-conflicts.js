// feature-sound-conflicts: feature (b) on a schematic search over four asserted literals. Node 1 is refuted: its
// dependency joins its children's, and its refutation cuts a key for the cache: the teeth are its core (the facts
// whose tags lie in that dependency), the key's tag is the dependency, and the key hangs on a hook for one search.
// Node 4, visited later, is a padlock: the teeth drop into its matching facts though it lacks a fact of node 1, so a
// cache hit locks it at once, with no split. The root's dependency becomes one conflict clause for the SMT core:
// every literal in it comes back negated, the split choices are torn off, and a4 never took part. Reuses the
// title's facet tiles, tags, red closure and clause without replaying its walk.
window.CracktroDeck.slide({
  id: "feature-sound-conflicts",
  scope: true,
  css: `
.sc { --ac: light-dark(#374bbb, #7b8ae0); --ink: light-dark(#1f2328, #e6edf3); --mut: light-dark(#59636e, #a3aec4);
  --red: light-dark(#cf222e, #f85149); --red2: light-dark(#b62324, #ff7b72); --amb: light-dark(#8a5a00, #e3b341);
  --edge: light-dark(#c3c9e8, #4a5590); --tile: light-dark(#f3f4fc, #1c265e); --fill: light-dark(#374bbb, #374bbb);
  --tagt: light-dark(#ffffff, #e6e9fa); --glow: light-dark(#cf222e33, #f8514955);
  color: var(--ink); font: 400 21px/1.4 var(--sans); }
.sc .cr-head { position: absolute; left: 72px; top: 40px; width: 1776px; gap: 14px; }
.sc .cr-head .kicker { margin: 0; color: var(--ac); font: 500 24px/1.2 var(--mono); letter-spacing: .08em; text-transform: uppercase; }
.sc .cr-head h2 { margin: 0; font: 700 54px/1.1 var(--display); white-space: nowrap; }
.sc .sc-fig { position: absolute; inset: 0; }
.sc .sc-wires { position: absolute; left: 0; top: 0; overflow: visible; pointer-events: none; }
.sc .sc-w { fill: none; stroke-width: 3; stroke-linecap: round; }
.sc .sc-w.t { stroke: var(--ac); }
.sc .sc-w.m { stroke: var(--mut); }
.sc .sc-w.d { stroke: var(--mut); stroke-dasharray: 8 9; }
.sc .sc-w.r { stroke: var(--red); }
.sc .sc-w.x { stroke: var(--red); stroke-width: 4; }
.sc .sc-ahm { fill: var(--mut); }
.sc .sc-aha { fill: var(--ac); }
.sc .sc-ahr { fill: var(--red); }
.sc .sc-box { position: absolute; box-sizing: border-box; border: 2px solid var(--edge); border-radius: 16px; background: var(--surface); }
.sc .sc-cap { font: 500 20px/1.25 var(--mono); color: var(--mut); white-space: nowrap; }
.sc .sc-mid { position: absolute; top: 50%; translate: 0 -50%; display: flex; align-items: center; gap: 10px; white-space: nowrap; }
.sc .sc-core { left: 72px; top: 164px; width: 1776px; height: 72px; z-index: 2; }
.sc .sc-lits { display: flex; gap: 8px; margin-left: 8px; }
.sc .sc-tag { position: relative; display: inline-block; box-sizing: border-box; width: 44px; padding: 1px 0; border-radius: 7px; text-align: center; font: 600 20px/1.3 var(--mono); white-space: nowrap; }
.sc .sc-tag.a { background: var(--fill); border: 1.5px solid var(--fill); color: var(--tagt); }
.sc .sc-tag.c { background: var(--surface); border: 1.5px dashed var(--amb); color: var(--amb); }
.sc .sc-tag.x::after { content: ""; position: absolute; left: 1px; right: 1px; top: 50%; border-top: 3px solid var(--red); rotate: -20deg; opacity: 0; transition: opacity .3s; }
.sc .sc-clause { display: inline-block; padding: 3px 12px; border: 2px solid var(--red); border-radius: 8px; font: 600 26px/1.25 var(--mono); color: var(--red2); white-space: nowrap; }
.sc .sc-lit { display: inline-block; }
.sc .sc-stack { display: grid; align-items: center; }
.sc .sc-stack > * { grid-area: 1 / 1; }
.sc .sc-ans { font: 600 32px/44px var(--sans); color: var(--ac); }
.sc .sc-unsat { font: 700 40px/44px var(--sans); color: var(--red); }
.sc .sc-node { width: 520px; height: 160px; }
.sc .sc-root { left: 700px; top: 300px; }
.sc .sc-n1 { left: 72px; top: 540px; }
.sc .sc-n4 { left: 1328px; top: 540px; border-style: dashed; }
.sc.sc-s3 .sc-n4 { border-style: solid; }
.sc .sc-node::after, .sc .sc-leaf::after { content: ""; position: absolute; inset: -6px; border: 3px solid var(--red); border-radius: 20px; box-shadow: 0 0 22px var(--glow); opacity: 0; transition: opacity .45s; pointer-events: none; }
.sc .sc-nh { position: absolute; left: 16px; right: 16px; top: 8px; height: 34px; display: flex; align-items: center; gap: 14px; }
.sc .sc-stat { display: flex; align-items: center; gap: 10px; font: 600 20px/1.25 var(--mono); color: var(--red2); white-space: nowrap; }
.sc .sc-tile { position: absolute; top: 50px; box-sizing: border-box; width: 112px; height: 52px; display: flex; align-items: center; justify-content: space-between; padding: 0 8px 0 14px; border: 1.5px solid var(--edge); border-radius: 10px; background: var(--tile); }
.sc .sc-f { font: 500 26px/1 var(--mono); color: var(--ink); }
.sc .sc-tile::after { content: ""; position: absolute; inset: -6px; border: 3px solid var(--ac); border-radius: 14px; opacity: 0; transition: opacity .4s; pointer-events: none; }
.sc .sc-dep { position: absolute; left: 16px; top: 112px; height: 34px; display: flex; align-items: center; gap: 7px; }
.sc .sc-dl { width: 128px; font: 500 20px/1.25 var(--mono); color: var(--mut); white-space: nowrap; }
.sc .sc-dep .cr-evb { margin-left: 6px; }
.sc .sc-leaf { width: 250px; height: 88px; }
.sc .sc-leaf .sc-nh { top: 4px; }
.sc .sc-leaf .sc-dep { top: 42px; }
.sc .sc-ghost { position: absolute; box-sizing: border-box; width: 250px; height: 88px; border: 2px dashed var(--edge); border-radius: 16px; }
.sc .sc-rack { position: absolute; left: 680px; top: 500px; width: 560px; height: 40px; box-sizing: border-box; display: flex; align-items: center; gap: 8px; padding: 0 14px; border: 2px solid var(--ac); border-radius: 10px; background: var(--surface); white-space: nowrap; }
.sc .sc-rk { font: 600 20px/1 var(--mono); color: var(--ac); }
.sc .sc-rn { display: flex; align-items: center; gap: 8px; margin-left: 14px; }
.sc .sc-rn .cr-evb + .sc-note { margin-left: 10px; }
.sc .sc-keyf { fill: var(--surface); stroke: var(--ac); stroke-width: 3; stroke-linejoin: round; }
.sc .sc-w.g { stroke: var(--edge); stroke-width: 2; }
.sc .sc-w.hk { stroke: var(--mut); stroke-width: 6; }
.sc .sc-w.st { stroke: var(--mut); stroke-width: 2.5; }
.sc .sc-teeth { position: absolute; left: 984px; top: 716px; }
.sc .sc-teeth .sc-tile { top: 0; }
.sc .sc-teeth .sc-tile::after { opacity: 1; }
.sc .sc-corel { position: absolute; left: 884px; top: 725px; height: 34px; display: flex; align-items: center; gap: 8px; padding: 0 6px; border-radius: 8px; background: var(--surface); font: 600 20px/1.25 var(--mono); color: var(--ac); white-space: nowrap; }
.sc .sc-ltag { position: absolute; left: 690px; top: 790px; height: 40px; box-sizing: border-box; display: flex; align-items: center; gap: 5px; padding: 0 12px 0 10px; border: 2px solid var(--ac); border-radius: 20px 8px 8px 20px; background: var(--surface); }
.sc .sc-ltag .sc-dl { width: auto; margin: 0 5px 0 4px; }
.sc .sc-hole { display: inline-block; box-sizing: border-box; width: 14px; height: 14px; border: 2.5px solid var(--mut); border-radius: 50%; }
.sc .sc-shk { fill: none; stroke: var(--mut); stroke-width: 16; transform: translateY(-34px); }
.sc .sc-why { display: flex; align-items: center; gap: 8px; font: 400 20px/1.25 var(--sans); color: var(--ink); white-space: nowrap; }
.sc .sc-perf { align-self: stretch; margin: 3px 4px; border-left: 2px dashed var(--red); }
.sc .sc-stub { transition: transform .45s cubic-bezier(.3, .7, .3, 1); }
.sc .sc-note { font: 400 21px/1.3 var(--sans); color: var(--ink); white-space: nowrap; }
.sc .sc-m { font-family: var(--mono); }
.sc .sc-pill { position: absolute; translate: -50% -50%; padding: 3px 12px; border: 1.5px solid var(--edge); border-radius: 999px; background: var(--surface); font: 500 22px/1.25 var(--mono); color: var(--ink); white-space: nowrap; }
.sc .sc-pill.m { font-size: 20px; color: var(--mut); }
.sc .sc-pill.r { border-color: var(--red); color: var(--red2); font-size: 20px; }
.sc .sc-pin { position: absolute; translate: -50% -50%; }
.sc .sc-lab { position: absolute; translate: -50% -50%; padding: 0 6px; border-radius: 6px; background: var(--surface); font: 500 20px/1.3 var(--mono); color: var(--mut); white-space: nowrap; }
.sc .sc-legend { position: absolute; left: 72px; top: 256px; display: grid; justify-items: start; gap: 6px; }
.sc .sc-key { display: flex; align-items: center; gap: 12px; padding: 5px 14px 5px 10px; border-radius: 10px; background: var(--surface); font: 400 20px/1.3 var(--sans); color: var(--ink); white-space: nowrap; }
.sc .sc-mp { box-sizing: border-box; height: 28px; display: inline-flex; align-items: center; padding: 0 9px; border: 1.5px solid var(--edge); border-radius: 999px; font: 500 20px/1 var(--mono); }
.sc .sc-sw { display: inline-block; box-sizing: border-box; width: 44px; height: 26px; border-radius: 8px; }
.sc .sc-sw.r { border: 3px solid var(--red); }
.sc .sc-sw.k { border: 3px solid var(--ac); }
.sc .sc-q { position: absolute; left: 680px; top: 860px; width: 560px; box-sizing: border-box; display: flex; align-items: center; gap: 12px; padding: 10px 16px; border: 2px dashed var(--ac); border-radius: 12px; background: var(--surface); font: 500 22px/1.35 var(--sans); color: var(--ink); }
.sc .sc-q b { color: var(--ac); font-weight: 700; }
.sc .sc-q.sc-a { border-style: solid; }
.sc .sc-drop { position: absolute; left: 1240px; top: 414px; height: 34px; display: flex; align-items: center; gap: 10px; padding: 0 8px; border-radius: 8px; background: var(--surface); font: 400 21px/1.3 var(--sans); color: var(--ink); white-space: nowrap; }
.sc .sc-lim { position: absolute; left: 680px; top: 954px; padding: 6px 16px; border-radius: 10px; background: var(--surface); font: 500 22px/1.3 var(--sans); color: var(--ink); white-space: nowrap; }
.sc .sc-lim b { color: var(--red2); font-weight: 700; }
.sc .sc-sten { position: absolute; z-index: 4; box-sizing: border-box; width: 124px; height: 64px; border: 3px solid var(--ac); border-radius: 14px; visibility: hidden; opacity: 0; pointer-events: none; }
.sc .cr-evb:not(:hover):not(:focus-visible):not(.cue) { opacity: 1; color: var(--ac); background: var(--surface); border-color: var(--ac); }
/* step state: hidden until its step; visibility keeps hidden buttons out of the tab order; --d delays only the reveal */
.sc .sc-st { opacity: 0; visibility: hidden; transition: opacity .35s, visibility 0s .35s; }
.sc.sc-s1 .sc-at1, .sc.sc-s2 .sc-at2, .sc.sc-s3 .sc-at3, .sc.sc-s4 .sc-at4, .sc.sc-s5 .sc-at5 {
  opacity: 1; visibility: visible; transition: opacity .45s var(--d, 0s), visibility 0s var(--d, 0s); }
.sc .sc-off { transition: opacity .3s, visibility 0s .3s; }
.sc.sc-s3 .sc-off3, .sc.sc-s4 .sc-off4, .sc.sc-s5 .sc-off5 { opacity: 0; visibility: hidden; transition: opacity .3s, visibility 0s .3s; }
.sc.sc-s1 .sc-leaf::after { opacity: 1; transition-delay: .5s; }
.sc.sc-s1 .sc-n1::after { opacity: 1; transition-delay: 1.2s; }
.sc.sc-s2 .sc-n1 .sc-tile.k::after { opacity: 1; transition-delay: .1s; }
/* the key's tooth: it hangs from the blade into each tooth fact, rides the stencils on the hit, and then marks each of
   node 4's facts a tooth dropped into; the accent ring keeps one meaning, core */
.sc .sc-tile::before, .sc .sc-sten::before { content: ""; position: absolute; left: 50%; top: -9px; width: 28px; height: 19px; translate: -50% 0; background: var(--ac); clip-path: polygon(0 0, 100% 0, 100% 42%, 50% 100%, 0 42%); opacity: 0; transition: opacity .4s; pointer-events: none; }
.sc .sc-sten::before { top: -4.5px; transition: none; }
.sc .sc-teeth .sc-tile::before, .sc[data-anim="4"] .sc-sten::before { opacity: 1; }
.sc.sc-s4 .sc-n4 .sc-tile.k::before { opacity: 1; transition-delay: 1s; }
.sc.sc-s4 .sc-n4::after { opacity: 1; transition-delay: 1.5s; }
.sc.sc-s5 .sc-root::after { opacity: 1; transition-delay: .4s; }
.sc.sc-s5 .sc-tag.x::after { opacity: 1; transition-delay: 1s; }
/* the padlock: node 4's shackle is open from step 3 and snaps shut, red, once the teeth have dropped in */
.sc.sc-s4 .sc-shk { transform: none; stroke: var(--red); transition: opacity .45s, visibility 0s, transform .3s cubic-bezier(.6, 0, .9, .5) 1.15s, stroke .25s 1.3s; }
/* the root's choice stubs tear off along the perforation before its literals fly into the clause */
.sc.sc-s5 .sc-stub { transform: translate(var(--tx), var(--ty)) rotate(var(--rot)); transition-delay: 1.1s; }
@keyframes sc-from { from { transform: translate(var(--fx, 0px), var(--fy, 0px)); } }
@keyframes sc-in { from { opacity: 0; } }
@keyframes sc-fly {
  from { visibility: visible; opacity: 1; transform: translate(var(--fx, 0px), var(--fy, 0px)); }
  90% { visibility: visible; opacity: 1; transform: none; }
  to { visibility: hidden; opacity: 0; transform: none; } }
.sc[data-anim="2"] .sc-sten { animation: sc-fly .8s cubic-bezier(.3, .7, .3, 1) .35s both; }
.sc[data-anim="2"] .sc-teeth .sc-tile { animation: sc-in .3s 1s both; }
.sc[data-anim="4"] .sc-sten { animation: sc-fly .9s cubic-bezier(.3, .7, .3, 1) .15s both; }
.sc[data-anim="5"] .sc-lit { animation: sc-from .75s cubic-bezier(.3, .7, .3, 1) 1.4s both; }
.sc.sc-inst *, .sc.sc-inst *::before, .sc.sc-inst *::after { transition: none !important; }
.sc.cr-still *, .sc.cr-still *::before, .sc.cr-still *::after, html.motion-off .sc *, html.motion-off .sc *::before, html.motion-off .sc *::after { animation: none !important; transition: none !important; }
@media (prefers-reduced-motion: reduce) { .sc *, .sc *::before, .sc *::after { animation: none !important; transition: none !important; } }
`,
  build: ({ h, s, head, stepper, uid, url }) => {
    const evJoin = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/util/stx_search_tree.h",
      file: "src/util/stx_search_tree.h",
      first: 1203,
      lines: [
        "+                        if (result == search_result::unsat) {",
        "+                            dep_tracker joined = nullptr;",
        "+                            for (dep_tracker d : n.conflict_deps())",
        "+                                joined = m_dep_mgr.mk_join(joined, d);",
        "+                            n.set_conflict(br_children_failed, joined);",
      ],
      mark: [1205, 1206, 1207],
      note: "When every branch of a node fails, dfs joins the recorded conflict dependencies into the node's own; nothing shrinks the result.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/util/stx_search_tree.h?plain=1#L1203-L1207",
    });
    const evNarrow = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/util/stx_search_tree.h",
      file: "src/util/stx_search_tree.h",
      first: 847,
      lines: [
        "+            // Narrow the over-approximate active set down to just the",
        "+            // facts that could have contributed to THIS conflict (see",
        "+            // filter_by_conflict_dep()'s comment) before interning",
        "+            // anything: a smaller recorded core matches (as a subset)",
        "+            // more future nodes, so this only ever helps the cache's hit",
        "+            // rate, never hurts its soundness.",
        "+            filter_by_conflict_dep(cs, n.conflict_dep());",
      ],
      mark: [853],
      note: "cache_insert keeps only the facts whose dependency lies inside the node's conflict dependency; the others are left out of the stored core.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/util/stx_search_tree.h?plain=1#L847-L853",
    });
    const evSolve = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/util/stx_search_tree.h",
      file: "src/util/stx_search_tree.h",
      first: 1414,
      lines: [
        "+            m_unsat_cores.clear();",
        "+            m_watch_list.clear();",
        "+            m_constraint_store.clear();",
        "+            m_constraint_store.init(compute_constraints(*m_root));",
      ],
      mark: [1414, 1415, 1416],
      note: "solve() empties the cache, its watch lists and the constraint store when it starts, so no entry outlives one search.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/util/stx_search_tree.h?plain=1#L1414-L1417",
    });
    const evProof = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/util/stx_search_tree.h",
      file: "src/util/stx_search_tree.h",
      first: 841,
      lines: [
        "+        void cache_insert(node const& n) {",
        "+            if (!m_unsat_cache_enabled || m_proof_tracker || !cache_eligible(n))",
        "+                return;",
        "+            vector<constraint_i const*> cs = compute_constraints(n);",
      ],
      mark: [842],
      note: "With a proof tracker attached, cache_insert returns at once: no entry is stored, since a hit has no proof step yet.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/util/stx_search_tree.h?plain=1#L841-L844",
    });
    const evHit = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #12027 · src/util/stx_search_tree.h",
      file: "src/util/stx_search_tree.h",
      first: 458,
      lines: [
        "+                // A cache hit counts as a leaf conflict: it carries the",
        "+                // dependency of the core it matched, whose leaves need not",
        "+                // occur in any conflict recorded so far.",
      ],
      mark: [458],
      note: "On a hit, dfs closes the node with set_conflict and skips its split; the hit counts as a leaf conflict.",
      href: "https://github.com/Z3Prover/z3/pull/12027/files#diff-fe41b67daba35bb6a916cd18c36aaf162f7053dd6a2c2646a6f844f5fb76a89eR458",
    });
    const evHitDep = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #12027 · src/util/stx_search_tree.h",
      file: "src/util/stx_search_tree.h",
      first: 899,
      lines: [
        "+        // Dependency of a hit on core `core_idx` at a node with",
        "+        // constraints `cs`. The core matches by content, and the node's",
        "+        // matching facts may rest on other leaves than those it was taken",
        "+        // from, so their dependencies are joined in. The stored dependency",
        "+        // adds the leaves of the original refutation that no fact carries,",
        "+        // such as outer literals queried by a plugin. Those are fixed",
        "+        // within the solve() that recorded the core, and the cache does",
        "+        // not outlive it.",
      ],
      mark: [900, 901],
      note: "core_dependency joins the stored dependency with the dependencies of the node's facts that match the core.",
      href: "https://github.com/Z3Prover/z3/pull/12027/files#diff-fe41b67daba35bb6a916cd18c36aaf162f7053dd6a2c2646a6f844f5fb76a89eR899",
    });
    const evLookup = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/util/stx_search_tree.h",
      file: "src/util/stx_search_tree.h",
      first: 566,
      lines: [
        "+        // Lookup is a *subset* check via one-watched-literal bookkeeping",
        "+        // (mirroring SAT's two-watched-literal scheme, but detecting a set",
        "+        // becoming fully ACTIVE rather than a clause becoming fully FALSE):",
        "+        // each core watches one literal currently absent from the node's",
        "+        // active set; when that literal becomes active, try_rewatch() looks",
        "+        // for another absent literal to move the watch to, and if none",
        "+        // exists every literal is active, so the core (hence the node) is",
        "+        // unsat. Backtracking only shrinks the active set, so an absent",
        "+        // watch stays absent across pop() - no undo bookkeeping needed.",
      ],
      mark: [566, 572],
      note: "A stored core fires once all of its facts are active at a node: a subset check, so the rest of the earlier state is not needed.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/util/stx_search_tree.h?plain=1#L566-L574",
    });
    const evReport = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/smt/theory_nseq.cpp",
      file: "src/smt/theory_nseq.cpp",
      first: 993,
      lines: [
        "+            if ((idx & 1) == 0) {",
        "+                // Exhausted splits discharge their local choices.",
        "+                if (expr* e = m_ambient->external_conditional_dep_expr(idx / 2))",
      ],
      mark: [994, 995],
      note: "report_conflict turns a choice leaf into a literal only if it is an external guess; a split's own choices drop out of the clause.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/smt/theory_nseq.cpp?plain=1#L993-L995",
    });
    const evClause = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/smt/theory_nseq.cpp",
      file: "src/smt/theory_nseq.cpp",
      first: 1035,
      lines: [
        "+            ctx.mk_clause(clause.size(), clause.data(),",
        "+                          ctx.mk_justification(justification_proof_wrapper(ctx, lemma)), CLS_TH_AXIOM);",
        "+        }",
        "+        else",
        "+            ctx.mk_th_axiom(get_id(), clause.size(), clause.data());",
        "+        ++m_num_conflicts;",
        "+    }",
      ],
      mark: [1039, 1040],
      note: "Either branch adds the clause to the SMT core as a theory axiom, and each report adds one to the nseq conflicts statistic.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/smt/theory_nseq.cpp?plain=1#L1035-L1041",
    });
    const evRootSplit = window.CracktroDeck.evidence({
      kind: "diff",
      title: "PR #11966 · src/ast/seq/seq_power_facet.cpp",
      file: "src/ast/seq/seq_power_facet.cpp",
      first: 264,
      lines: [
        "+// `U^n := epsilon` under `n <= 0`.",
        "+static void unfold_empty(eq_tree::node& n, power_facet& f, unsigned idx, eq_tree::dep_tracker dep) {",
        "+    arith_util& a = f.get_arith_util();",
        "+    str_power p = f.powers()[idx]; // copy: broadcast_subst may reallocate m_pows",
        "+    expr_ref_vector empty(a.get_manager());",
        "+    get_ambient(n).solver_facet_ref().add_constraint(a.mk_le(p.m_n, a.mk_int(0)), dep, nullptr, symbol(\"power-nonpositive-exponent-guard\"));",
        "+    broadcast_subst(n, p.m_e, empty, dep, p.m_proof, symbol(\"power-nonpositive-unfold\"));",
      ],
      mark: [269, 270],
      note: "A rewriting split such as power-peel writes each case's guard and rewrite with the equation's own dependency, dep; no choice leaf is made. Guessing splits add one through add_assumption.",
      href: "https://github.com/Z3Prover/z3/blob/1711fac2d7202915cf238d722c48db21de91bdc9/src/ast/seq/seq_power_facet.cpp?plain=1#L264-L270",
    });

    // at(k, d): hidden until step k, revealed after d seconds; off(k): shown until step k.
    const at = (k, d = 0, cls = "", style = "") => ({ class: `sc-st sc-at${k} ${cls}`.trim(), style: `--d: ${d}s;${style ? " " + style : ""}` });
    const tag = t => h("span", { class: `sc-tag ${t[0] === "c" ? "c" : "a"}` }, t);
    const tags = list => list.map(tag);
    const cap = t => h("span", { class: "sc-cap" }, t);
    const fact = (f, t, cls = "", i = null) =>
      h("div", { class: `sc-tile ${cls}`.trim(), ...(i == null ? {} : { style: `left: ${16 + i * 124}px` }) }, h("span", { class: "sc-f" }, f), tag(t));
    const dl = t => h("span", { class: "sc-dl" }, t);
    const m = t => h("span", { class: "sc-m" }, t);

    // Schematic search: the root's split rewrites φ2 (node 1) or φ3 (node 4) into ψ; each ψ keeps the tag of the fact
    // it rewrites, and the split adds no choice tag (as for power-peel). Node 1's split guesses: c1 and c2.
    const ROOT = [["φ1", "a1"], ["φ2", "a2"], ["φ3", "a3"], ["φ4", "a4"]];
    const N1 = [["φ1", "a1", "k"], ["ψ", "a2", "k"], ["φ3", "a3"], ["φ4", "a4"]];
    const N4 = [["φ1", "a1", "k"], ["φ2", "a2"], ["ψ", "a3", "k"], ["φ4", "a4"]];

    const ans = h("span", { class: "sc-ans sc-off sc-off5" }, "sat or unsat?");
    const lits = ["¬a1", "¬a2", "¬a3"].map(t => h("span", { class: "sc-lit" }, t));
    const core = h(
      "div",
      { class: "sc-box sc-core" },
      h("div", { class: "sc-mid", style: "left: 22px" }, cap("SMT core · asserted literals"), h("span", { class: "sc-lits" }, tags(["a1", "a2", "a3", "a4"]))),
      h("div", at(5, 1.3, "sc-mid", "left: 936px"), h("span", { class: "sc-clause" }, lits[0], " ∨ ", lits[1], " ∨ ", lits[2]), evClause),
      h("div", { class: "sc-mid", style: "left: 1420px" }, cap("check-sat"), h("span", { class: "sc-stack" }, ans, h("span", at(5, 2.2, "sc-unsat"), "unsat"))),
    );

    // The root's dependency is a slip: the choice stubs tear off along the perforation, the literals go to the clause.
    const stub = (t, tx, ty, rot) => h("span", { class: "sc-tag c x sc-stub", style: `--tx: ${tx}px; --ty: ${ty}px; --rot: ${rot}deg` }, t);
    const rootTags = ["a1", "a2", "a3"].map(tag);
    const root = h(
      "div",
      { class: "sc-box sc-node sc-root" },
      h("div", { class: "sc-nh" }, cap("node 0"), h("span", at(1, 0.3, "sc-why"), "rewrites, not guesses: no choice tag", evRootSplit)),
      ROOT.map(([f, t], i) => fact(f, t, "", i)),
      h("div", at(5, 0.4, "sc-dep"), dl("dependency"), ...rootTags, h("i", { class: "sc-perf", "aria-hidden": "true" }), stub("c1", 2, 7, -9), stub("c2", 9, 5, 13)),
    );

    const n1 = h(
      "div",
      { class: "sc-box sc-node sc-n1" },
      h("div", { class: "sc-nh" }, cap("node 1")),
      N1.map(([f, t, k], i) => fact(f, t, k, i)),
      h("div", at(1, 0.9, "sc-dep"), dl("dependency"), ...tags(["a1", "a2", "c1", "c2"]), evJoin),
    );
    const leaf = (n, x, list) =>
      h(
        "div",
        at(1, 0, "sc-box sc-leaf", `left: ${x}px; top: 760px`),
        h("div", { class: "sc-nh" }, cap(`node ${n}`), h("span", { class: "sc-stat" }, "clash")),
        h("div", { class: "sc-dep" }, ...tags(list)),
      );

    // The cache entry as a key: its teeth are the core's two facts, its tag the dependency; it hangs on the cache's hook.
    const cardTiles = [fact("φ1", "a1", "", 0), fact("ψ", "a2", "", 1)];
    const rack = h(
      "div",
      at(2, 0.1, "sc-rack"),
      h("span", { class: "sc-rk" }, "cache"),
      h("span", at(2, 1.6, "sc-rn"), h("span", { class: "sc-note" }, "one search only"), evSolve, h("span", { class: "sc-note" }, "off under proofs"), evProof),
    );
    const teeth = h("div", at(2, 0.1, "sc-teeth"), ...cardTiles);
    const coreLabel = h("div", at(2, 1.3, "sc-corel"), "core", evNarrow);
    const keyTag = h("div", at(2, 1.0, "sc-ltag"), h("i", { class: "sc-hole", "aria-hidden": "true" }), dl("dependency"), ...tags(["a1", "a2", "c1", "c2"]));

    const n4Tiles = N4.map(([f, t, k], i) => fact(f, t, k, i));
    const n4 = h(
      "div",
      { class: "sc-box sc-node sc-n4" },
      h(
        "div",
        { class: "sc-nh" },
        cap("node 4"),
        h(
          "span",
          { class: "sc-stack" },
          h("span", { class: "sc-cap sc-off sc-off3" }, "visited later"),
          h("span", at(4, 1.1, "sc-stat"), "cache hit, no split", evHit),
        ),
      ),
      h("div", at(3, 0.1), ...n4Tiles),
      h("div", at(4, 1.5, "sc-dep"), dl("dependency"), ...tags(["a1", "a2", "a3", "c1", "c2"]), evHitDep),
    );
    const ghost = x => h("div", at(3, 0.6, "sc-ghost", `left: ${x}px; top: 760px`));

    // Stencils: textless outlines of the core's two facts. They lift off node 1 into the key's teeth when the key is cut
    // and, carrying a tooth, off the teeth into node 4's matching facts on the hit, then hide; the tooth mark stays.
    const stens = [0, 1].map(() => h("i", { class: "sc-sten", "aria-hidden": "true" }));

    const ah = uid("ah"), aha = uid("aha"), ahr = uid("ahr");
    const mk = (id, cls) => s("marker", { id, viewBox: "0 0 10 10", refX: 8, refY: 5, markerWidth: 5, markerHeight: 5, orient: "auto" }, s("path", { class: cls, d: "M0,0 L10,5 L0,10 z" }));
    const w = (cls, d, o = {}) => s("path", { class: `sc-w ${cls}`, d, ...o });
    // The key: a bow with a hole at (766,680), hung on the hook through the hole; the blade runs to the teeth's far end.
    const bow = "M696,680 a70,70 0 1,0 140,0 a70,70 0 1,0 -140,0 Z M738,680 a28,28 0 1,0 56,0 a28,28 0 1,0 -56,0 Z";
    const blade = "M826,650 L1252,650 Q1262,650 1262,660 L1262,700 Q1262,710 1252,710 L826,710 Z";
    const wires = s(
      "svg",
      { class: "sc-wires", width: 1920, height: 1080, viewBox: "0 0 1920 1080", "aria-hidden": "true" },
      s("defs", {}, mk(ah, "sc-ahm"), mk(aha, "sc-aha"), mk(ahr, "sc-ahr")),
      w("m", "M880,238 L880,294", { "marker-end": url("ah") }),
      w("t", "M790,460 L332,540"),
      w("d sc-off sc-off3", "M1130,460 L1588,540"),
      w("t sc-st sc-at3", "M1130,460 L1588,540"),
      w("t sc-st sc-at1", "M262,700 L197,760"),
      w("t sc-st sc-at1", "M402,700 L467,760"),
      w("r sc-st sc-at1", "M262,700 L197,760", { "--d": ".5s" }),
      w("r sc-st sc-at1", "M402,700 L467,760", { "--d": ".5s" }),
      w("d sc-st sc-at3", "M1522,700 L1453,760", { "--d": ".6s" }),
      w("d sc-st sc-at3", "M1654,700 L1723,760", { "--d": ".6s" }),
      w("x sc-st sc-at4", "M1346,776 L1560,832", { "--d": "1.2s" }),
      w("x sc-st sc-at4", "M1616,776 L1830,832", { "--d": "1.2s" }),
      w("hk sc-st sc-at2", "M766,540 L766,686 A10,10 0 0,1 746,686 L746,673", { "--d": ".1s" }),
      s("path", { class: "sc-keyf sc-st sc-at2", d: blade, "--d": ".2s" }),
      w("g sc-st sc-at2", "M866,680 L990,680", { "--d": ".2s" }),
      s("path", { class: "sc-keyf sc-st sc-at2", d: bow, "fill-rule": "evenodd", "--d": ".2s" }),
      w("st sc-st sc-at2", "M766,708 C768,752 716,762 712,800", { "--d": "1s" }),
      w("t sc-st sc-at2", "M598,680 L686,680", { "marker-end": url("aha") }),
      s("path", { class: "sc-shk sc-st sc-at3", d: "M1700,596 L1700,488 A64,64 0 0,1 1828,488 L1828,546", "--d": ".3s" }),
      w("t sc-st sc-at4", "M1270,680 L1320,680", { "marker-end": url("aha") }),
      w("r sc-st sc-at5", "M790,460 L332,540"),
      w("r sc-st sc-at5", "M1130,460 L1588,540"),
      w("r sc-st sc-at5", "M1110,298 L1110,244", { "marker-end": url("ahr"), "--d": "1.2s" }),
    );

    const key = (sw, text, o = {}) => h("span", { class: "sc-key", ...o }, sw, text);
    const legend = h(
      "div",
      { class: "sc-legend" },
      key(tag("a1"), "tag: the literal a fact rests on"),
      key(h("span", { class: "sc-mp" }, "φ↦ψ"), "case edge: ψ keeps φ's tag"),
      key(tag("c1"), "split choice", at(1, 0, "sc-key")),
      key(h("i", { class: "sc-sw r" }), "refuted", at(1, 0.5, "sc-key")),
      key(h("i", { class: "sc-sw k" }), "core: facts tagged within the dependency", at(2, 0.1, "sc-key")),
    );

    const fig = h(
      "div",
      { class: "sc-fig", role: "group" },
      wires,
      core,
      legend,
      root,
      n1,
      leaf(2, 72, ["a1", "a2", "c1"]),
      leaf(3, 342, ["a1", "a2", "c2"]),
      rack,
      teeth,
      coreLabel,
      keyTag,
      n4,
      ghost(1328),
      ghost(1598),
      h("span", { class: "sc-pill m", style: "left: 866px; top: 266px; translate: -100% -50%" }, "final check"),
      h("span", at(5, 2.2, "sc-pill r", "left: 1124px; top: 270px; translate: 0 -50%"), "conflict clause"),
      h("span", { class: "sc-pill", style: "left: 561px; top: 500px" }, "φ2↦ψ"),
      h("span", { class: "sc-pill", style: "left: 1359px; top: 500px" }, "φ3↦ψ"),
      h("span", at(1, 0, "sc-pin", "left: 229px; top: 730px"), tag("c1")),
      h("span", at(1, 0, "sc-pin", "left: 435px; top: 730px"), tag("c2")),
      h("span", at(2, 1.1, "sc-lab", "left: 643px; top: 656px"), "store"),
      h("div", at(3, 1.0, "sc-q sc-off sc-off4"), h("span", {}, h("b", {}, "Predict: "), "to close node 4 from the cache, is node 1's whole state needed, or only its core?")),
      h("div", at(4, 1.8, "sc-q sc-a"), h("span", {}, h("b", {}, "Only the core: "), "node 4 lacks ", m("φ3"), ", yet closes."), evLookup),
      h("div", at(5, 1.1, "sc-drop"), "choices drop out", evReport),
      h("div", at(5, 2.4, "sc-lim"), h("b", {}, "Sound, not minimal:"), " no pass shrinks cores or clauses"),
      ...stens,
    );

    const el = h("section", { class: "slide sc" }, head("Features · sound conflicts", "Refutations become clauses; their cores close later nodes"), fig);

    // Flights are measured on the live layout (stage pixels = screen pixels / scale) just before a step animates.
    const aim = (node, src, dst) => {
      const scale = el.getBoundingClientRect().width / 1920;
      if (!(scale > 0)) return;
      const a = src.getBoundingClientRect(), b = dst.getBoundingClientRect();
      node.style.setProperty("--fx", `${Math.round((a.left - b.left) / scale)}px`);
      node.style.setProperty("--fy", `${Math.round((a.top - b.top) / scale)}px`);
    };
    // A stencil rests on its destination tile's ring (6px outside the tile) and starts on its source tile's.
    const lay = (sten, src, dst) => {
      const scale = el.getBoundingClientRect().width / 1920;
      if (!(scale > 0)) return;
      const f = fig.getBoundingClientRect(), b = dst.getBoundingClientRect();
      sten.style.left = `${Math.round((b.left - f.left) / scale) - 6}px`;
      sten.style.top = `${Math.round((b.top - f.top) / scale) - 6}px`;
      aim(sten, src, dst);
    };
    const n1Tiles = [...n1.querySelectorAll(".sc-tile")];
    const measure = step => {
      if (step === 2) stens.forEach((t, i) => lay(t, n1Tiles[i], cardTiles[i]));
      if (step === 4) stens.forEach((t, i) => lay(t, cardTiles[i], n4Tiles[2 * i]));
      if (step === 5) lits.forEach((t, i) => aim(t, rootTags[i], t));
    };

    const DESCRIBE = [
      "Node 1's split guesses, so its two cases add the choice tags c1 and c2; the root's split only rewrites a fact, so it adds no choice tag. Both children of node 1, nodes 2 and 3, clash and close red, resting on a1, a2, c1 and on a1, a2, c2. Node 1 is refuted: its dependency joins theirs, a1, a2, c1, c2.",
      "Node 1's refutation cuts a key that hangs on the cache's hook: its teeth are the core, φ1 tagged a1 and ψ tagged a2, the facts whose tags lie in node 1's dependency, and its tag holds that dependency, a1, a2, c1, c2. φ3 and φ4 rest on other literals and are left out. The key hangs for one search only, and with proofs on no key is cut.",
      "The search walks to node 4, the root's other case, where φ3 became ψ: it holds φ1 tagged a1, φ2 tagged a2, ψ tagged a3 and φ4 tagged a4, but not φ3. Its padlock is open, and a split would come next. Predict: is node 1's whole state needed to close it from the cache, or only its core?",
      "Only the core: the key's teeth, φ1 and ψ, drop into node 4's matching facts by content and leave the key's tooth mark on each; its other facts do not matter. A cache hit locks node 4 at once, and the split never happens. Its dependency joins the key's tag with its matching facts' tags: a1, a2, a3, c1, c2, with a3 new and a2 carried along by the key's tag, not by φ2.",
      "The root closes red: its dependency joins its children's, a1, a2, a3, c1, c2. Every literal in it comes back negated in one conflict clause for the SMT core, ¬a1 ∨ ¬a2 ∨ ¬a3; the split choices c1 and c2 are torn off, and a4 never took part. check-sat answers unsat. Sound, not minimal: no pass shrinks a core or a clause.",
    ];
    const LABELS = [
      "A schematic search over four asserted literals of the SMT core, a1 to a4. Final check builds the root, node 0, with facts φ1 to φ4, each tagged with the literal it rests on, its dependency. The root's split rewrites φ2 into ψ for node 1, explored first, and φ3 into ψ for node 4, visited later; each ψ keeps the tag of the fact it rewrites. Sat or unsat?",
      ...DESCRIBE,
    ];

    return {
      group: "features",
      el,
      notes: [
        "What: Feature (b) on a schematic search: four asserted literals a1 to a4, facts φ1 to φ4 and ψ, split choices c1 and c2; no run, no counts. The root's split rewrites, like power_peel::split: unfold_empty puts the case's guard into the arithmetic facet and applies the rewrite with broadcast_subst, both under the equation's own dependency, so the case adds no choice tag. Node 1's split guesses, like model completion or regex-pair-completion: add_assumption makes a split-local choice leaf (add_conditional_dep with external false), here c1 and c2. Node 1 is refuted: when every branch fails, stx::search_tree::dfs joins the recorded conflict dependencies (mk_join over conflict_deps()) and records br_children_failed. The node is pure, so cache_insert stores its facts narrowed by filter_by_conflict_dep to those whose dependency lies in the conflict dependency (φ1 and ψ, the key's teeth), with that dependency (the key's tag). Node 4, visited later, lacks φ3 but holds φ1 and ψ by content, so cache_lookup's subset check fires and set_conflict closes it with no split (the padlock shuts); core_dependency joins the stored dependency with the matching facts', φ1 and ψ, which keep the key's tooth mark (a3 is new; a2 rides along in the key's tag, so φ2 stays unmarked). The root's dependency reaches theory_nseq::report_conflict, which negates each assumption leaf and keeps a choice leaf only if it is an external guess (seq_ambient_context.h: external guesses guard the enclosing SMT clause, unlike split-local choices), so c1 and c2 are torn off and the SMT core gets ¬a1 ∨ ¬a2 ∨ ¬a3; a4 never entered a dependency.",
        "Why: Answers the question feature-regex-engine ends on, what the SMT core gets back from a refuted node, and shows what the title's walk does not: how dependency leaves become clause literals and how one refutation closes a later node. The key is the cache entry: teeth for the stored core, tag for its dependency, hook for one search. The padlock opens by a subset: the teeth drop into matching facts, and extra facts do not matter. Limits: sound, not minimal, since no pass shrinks a core or a clause; with proofs on, cache_insert returns at once (a hit has no proof step yet); solve() clears the cache, so no entry outlives one search. With proofs on, a rewriting split's guard still enters the proof as a hypothesis, and PR #12199 counts such a parentless fact as the split's choice in a proof; it adds no choice tag to the dependency. The join runs over every conflict dependency recorded at the node during the search, here exactly its children's. Nodes 2 and 3 leave entries too (pure leaf conflicts are cached). Leaf encoding is on dependency-cores, watch lists and cache statistics on unsat-cache, proof steps on feature-checked.",
        "When: Opening: the SMT core with a1 to a4, the root, node 1 and node 4, dashed, visited later. At press 1 point at the root's note: its split rewrites, node 1's guesses. Before press 4 ask: is node 1's whole state needed, or only its core? Node 4 lacks φ3, so only the core can match: the teeth drop in and the padlock shuts. Outgoing question: can anyone check those refutations? feature-checked answers with proof steps and a walk proved in Lean.",
      ].join("\n"),
      ...stepper(5, {
        el,
        describe: DESCRIBE,
        onStep(i, n, { direction, instant }) {
          if (instant) el.classList.add("sc-inst");
          for (let k = 1; k <= 5; k++) el.classList.toggle(`sc-s${k}`, i >= k);
          const animate = i > 0 && direction > 0 && !instant && !window.CracktroDeck.reducedMotion();
          if (animate) {
            measure(i);
            el.dataset.anim = String(i);
          } else delete el.dataset.anim;
          fig.setAttribute("aria-label", LABELS.slice(0, i + 1).join(" "));
          if (instant) {
            void el.offsetWidth;
            el.classList.remove("sc-inst");
          }
        },
      }),
    };
  },
});
