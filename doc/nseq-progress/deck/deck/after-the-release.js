window.CracktroDeck.slide({
  id: "after-the-release",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("setting", {
      cls: "ck-stub",
      kick: "The setting · Peak · Dense canvas grid",
      heading: "Reports after the release",
      status: "Measured",
      live: {
        lever: "filter the issue tiles by state and fix",
        observable: "the open tiles with no linked fix",
        prediction: "how many open issues have no linked fix?",
      },
      thesis: "After 5.5.0, 11 issues were filed about the new solver: 3 are closed by merged fixes that no numbered release ships yet, and 8 remain open, 5 of them without a linked fix.",
      beats: [
        {
          text: "Between the release and the snapshot, 11 issues about the new solver were filed, and 8 are still open.",
          visual: "grid of 11 tiles in filing order, neutral labels only, no titles and no reporters; 8 tiles stay outlined as open; notes: filing window 2026-12-05 to 2026-12-21, kinds kept off the slide",
        },
        {
          text: "Three were closed by merged fixes, on 2026-12-06 and 2026-12-09, and another merged fix of 2026-12-09 addresses part of an issue that stays open.",
          visual: "notes: fix and issue numbers; three tiles turn green on their merge dates and one more turns half green",
        },
        {
          text: "Of the 8 open issues, 2 have a fix waiting in an open pull request, 1 is partly addressed and 5 have no linked fix yet.",
          visual: "live filter: the reader first guesses how many open tiles have no linked fix, then toggles 'fix merged', 'fix waiting', 'partly addressed' and 'no linked fix'; notes: issue numbers only",
        },
        {
          text: "The population was reviewed by hand: a keyword search finds 9 of the 11, and a wider search of 12 terms returned 44 candidates, each read before it was counted.",
          visual: "notes: #11982 and #12170 do not mention nseq, so the keyword search misses them; #12201 and #12202 were left out as not specific to strings",
        },
        {
          text: "Why it matters: the fixes are on master but in no numbered release: 5.5.0 is still the latest, and so far the fixes are available only in nightly builds.",
          visual: "notes: the Nightly pre-release of 2026-12-19 at b79f20fc6, with all 4 merged fixes; 0 of 4 merged fixes in 5.5.0",
        },
      ],
      intro: [
        ["Layout", "Dense canvas grid: one tile per post-release issue, filterable by state and fix"],
        [
          "Rendering",
          "no panel; issue and pull-request numbers go to notes, since people wrote them and a generated-item panel would mislabel them.",
        ],
      ],
      limits: [
        "Neutral wording only: no issue titles or bodies, no reporters, and no kind groups until the coordinator confirms how one regression is grouped.",
        "No speed claims: the timeouts are user reports, not a measured comparison with 5.4.2.",
        "The population is fixed in the helper and extended only by a person; reopen when an issue changes state, a waiting fix merges or a numbered release follows 5.5.0.",
      ],
      chips: [
        {
          label: "Issues after the release",
          badge: "Measured",
          tip: "11 issues about the sequence solver were filed between the integration and the snapshot (2026-12-05 to 2026-12-21); 8 are open.",
          lit: "1",
          ev: "ar-reviewed",
        },
        {
          label: "A merged fix",
          badge: "PR",
          tip: "The 3 closed issues were each closed by a merged fix; one more merged fix addresses part of an issue that stays open.",
          lit: "2",
          ev: "ar-fixes",
          href: "https://github.com/Z3Prover/z3/pull/11987",
        },
        {
          label: "An open fix",
          badge: "PR",
          tip: "Of the 8 open issues, 2 have an open fix, 1 is partly addressed and 5 have no linked fix yet.",
          lit: "3",
          ev: "ar-open",
          href: "https://github.com/Z3Prover/z3/pull/12163",
        },
        {
          label: "How the issues were found",
          badge: "Measured",
          tip: "A keyword search finds 9 of the 11; a widened search of 12 terms returned 44 candidates, each reviewed by hand.",
          lit: "4",
          ev: "ar-method",
        },
        {
          label: "Release status",
          badge: "Measured",
          tip: "No numbered release has followed 5.5.0; the merged fixes are available only in nightly builds so far.",
          lit: "5",
          ev: "ar-release",
        },
      ],
      panels: [],
    });
    return { group: "setting", notes: "What: Storyboard stub for Reports after the release: Dense canvas grid: one tile per post-release issue, filterable by state and fix.\nWhy: After 5.5.0, 11 issues were filed about the new solver: 3 are closed by merged fixes that no numbered release ships yet, and 8 remain open, 5 of them without a linked fix.\nWhen: Live: filter the issue tiles by state and fix; predict: how many open issues have no linked fix?", el: sb.el, ...sb.hooks };
  },
});
