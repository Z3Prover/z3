window.CracktroDeck.slide({
  id: "three-eras",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("setting", {
      cls: "ck-stub",
      kick: "The setting · Establisher · Stepped timeline and crew clusters",
      heading: "How nseq became the default",
      status: "Measured",
      live: {
        lever: "a playhead dragged through 2026",
        observable: "monthly bars fill under the five era bands",
        prediction: "which month was busiest?",
      },
      thesis: "nseq became Z3's default string solver in 5.5.0 on 2026-12-05 through one squash merge; much of the branch work behind it never passed through a pull request.",
      beats: [
        {
          text: "Start at the release: 5.5.0, published on 2026-12-05, is the first release with nseq as the default string solver; 5.4.2, published on 2026-12-03, was the last with the classic solver.",
          visual: "panel “RELEASE_NOTES.md: Version 5.5.0”; the timeline opens at the release and rewinds",
        },
        {
          text: "Its history counts 236 merged items in five eras: the c3 branch, components landed on master, the c3mv branch, the integration, and the work on master after it.",
          visual: "live playhead: the reader first guesses the busiest month, then drags through 2026 while the monthly bars fill (2026-03 48, 2026-08 62, 2026-11 37, 2026-12 44) under the five era bands (57, 95, 52, 1, 31); notes: 181 pull requests and 55 direct commits",
        },
        {
          text: "Much of the branch work never went through a pull request: the two branches hold 602 and 399 commits behind 57 and 52 pull requests, and c3mv reached master as one squash merge on 2026-12-04.",
          visual: "notes: 535 and 353 of those commits touch nseq paths; 20 commits on c3 name the ZIPT prototype; the squash merge is #11966; the branch lanes fold into master at the integration",
        },
        {
          text: "Why it matters: one squash merge swapped the solvers, adding the 27 files of the new one and removing the 10 of the classic one, while the branch commits behind it stay off master: nseq's history is read on two branches, not only in master's pull requests.",
          visual: "notes: under src/, 131 files changed (+32,943 / −10,490); no headline totals; the two branch lanes merge into master at one point",
        },
      ],
      intro: [
        ["Layout", "Stepped timeline and crew clusters: five eras of merged work on one axis"],
        [
          "Rendering",
          "one Markdown panel (the 5.5.0 release notes); every count follows the helper's counted-item rule, quoted in the ledger.",
        ],
      ],
      limits: [
        "Never the integration's headline file totals: they count fstar/ deletions and lean/ files.",
        "No release-notes commit or contributor counts: they do not reproduce with these queries.",
        "Branch tips are pinned; if a branch moves or is deleted, rerun with the pins and say so.",
        "Merge dates only: anything that follows in time is told as 'after', never as a cause.",
      ],
      chips: [
        {
          label: "RELEASE_NOTES.md: Version 5.5.0",
          badge: "Markdown",
          tip: "z3-5.5.0, published 2026-12-05 00:32 UTC, is the first release that contains #11966: its tree has theory_nseq and no theory_seq, and smt.string_solver defaults to nseq. z3-5.4.2, published 2026-12-03, was the last with theory_seq and the default seq. At the snapshot the default is still nseq.",
          lit: "1",
          ev: "te-release",
          href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L6-L8",
        },
        {
          label: "Counted items by era",
          badge: "Measured",
          tip: "236 counted items (181 merged PRs and 55 direct master commits), merged between 2026-03-02 and 2026-12-22, fall into five eras: c3 branch PRs 57 (2026-03-02..06-10), components landed on master 95 (57 PRs + 38 direct commits, 06-26..11-12), c3mv branch PRs 52 (09-09..12-04), the integration PR…",
          lit: "2",
          ev: "te-eras",
        },
        {
          label: "Counted items by month",
          badge: "Measured",
          tip: "Counted items per month of merge: 2026-03 48, 04 5, 05 1, 06 7, 07 11, 08 62, 09 15, 10 6, 11 37, 12 44 (to 12-22). March is the c3 start, August the peak of components landed on master (34 PRs + 28 direct commits), November the c3mv PR wave (36), December the integration and the fixes after it.",
          lit: "2",
          ev: "te-months",
        },
        {
          label: "Branch commits off master",
          badge: "Measured",
          tip: "Much of the branch work never went through a PR: c3 holds 602 non-merge commits that are not reachable from master (2026-03-01..09-26), 535 of them on nseq paths and 167 touching theory_nseq.cpp; c3mv holds 399 (2026-09-01..12-04; 353 and 110), squashed into #11966.",
          lit: "3 4",
          ev: "te-branches",
        },
        {
          label: "PR #11908",
          badge: "PR",
          tip: "PR #11966 merged c3mv into master on 2026-12-04 (436 commits, squashed). Under src/ it changed 131 files (+32,943/-10,490): src/ast 62 files (+15,543/-1,915), src/test 26 (+12,768/-323), src/smt 23 (+2,939/-8,197) and src/util 1 (+1,466).",
          lit: "3 4",
          ev: "te-integration",
          href: "https://github.com/Z3Prover/z3/pull/11908",
        },
      ],
      panels: [
        {
          lit: "1",
          title: "RELEASE_NOTES.md: Version 5.5.0",
          button: window.CracktroDeck.evidence({
            kind: "markdown",
            title: "RELEASE_NOTES.md: Version 5.5.0",
            file: "RELEASE_NOTES.md",
            first: 6,
            lines: [
              "This release makes `theory_nseq` the default sequence and string solver and",
              "removes the legacy `theory_seq`. The new solver uses a generic, plugin-based",
              "search-tree engine, with separate constraint modules called facets. This",
            ],
            mark: [6, 7],
            note: "The release notes open with the switch of the default solver; the counts on the next line are not used (they do not reproduce with these queries).",
            href: "https://github.com/Z3Prover/z3/blob/3d30d3a1ac0d59f46dfb429952bd77d05049e925/RELEASE_NOTES.md?plain=1#L6-L8",
          }),
        },
      ],
    });
    return { group: "setting", key: "three-eras", notes: "What: Storyboard stub for How nseq became the default: Stepped timeline and crew clusters: five eras of merged work on one axis.\nWhy: nseq became Z3's default string solver in 5.5.0 on 2026-12-05 through one squash merge; much of the branch work behind it never passed through a pull request.\nWhen: Live: a playhead dragged through 2026; predict: which month was busiest?", el: sb.el, ...sb.hooks };
  },
});
