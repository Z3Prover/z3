window.CracktroDeck.slide({
  id: "nseq-inventory",
  scope: true,
  build: ({ storyboard }) => {
    const sb = storyboard("setting", {
      cls: "ck-stub",
      kick: "The setting · Release · Clickable explorer",
      heading: "Every component on one map",
      status: "Composite",
      quiet: "exploration of a map, not a simulation",
      thesis: "Every component is one tile, coloured by layer: 42 tiles in 7 layers, and the missing Lean export is a tile marked missing.",
      beats: [
        { text: "Facets are the largest layer, 19 tiles, with the regex engine among them." },
        { text: "Then smt-integration 6, certification 5, tooling 4, search 3, proof 3 and arith-ambient 2." },
        { text: "Lean sits in certification, with the export from proofs to Lean marked missing." },
        { text: "A click on a tile opens the slide that explains it." },
      ],
      intro: [
        [
          "Layout",
          "Clickable explorer: 42 component tiles coloured by their 7 inventory layers; a click opens the slide that tells it",
        ],
      ],
      limits: ["Tiles show placement, not size or maturity."],
      chips: [
        { label: "facet · 19", badge: "Layer", tip: "19 of the 42 components sit in the facet layer.", lit: "1" },
        {
          label: "smt-integration · 6",
          badge: "Layer",
          tip: "6 of the 42 components sit in the smt-integration layer.",
          lit: "2",
        },
        {
          label: "certification · 5",
          badge: "Layer",
          tip: "5 of the 42 components sit in the certification layer.",
          lit: "2 3",
        },
        { label: "tooling · 4", badge: "Layer", tip: "4 of the 42 components sit in the tooling layer.", lit: "2" },
        { label: "search · 3", badge: "Layer", tip: "3 of the 42 components sit in the search layer.", lit: "2" },
        { label: "proof · 3", badge: "Layer", tip: "3 of the 42 components sit in the proof layer.", lit: "2" },
        { label: "arith-ambient · 2", badge: "Layer", tip: "2 of the 42 components sit in the arith-ambient layer.", lit: "2" },
      ],
      strip: "Layers",
      panels: [],
    });
    return { group: "setting", notes: "What: Storyboard stub for Every component on one map: Clickable explorer: 42 component tiles coloured by their 7 inventory layers; a click opens the slide that tells it.\nWhy: Every component is one tile, coloured by layer: 42 tiles in 7 layers, and the missing Lean export is a tile marked missing.\nWhen: Quiet: exploration of a map, not a simulation", el: sb.el, ...sb.hooks };
  },
});
