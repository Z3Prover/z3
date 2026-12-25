// The nseq-progress talk: one module per slide in deck/<id>.js and one section per slide in slides/<id>.md; edit them together.
// Until its visual lands, each slide is a storyboard card drawn by the kit's storyboard() from the slide's dossier.
(() => {
  const TITLE = "nseq: Z3's sequence solver";
  const css = `
    .sb { box-sizing: border-box; display: flex; flex-direction: column; gap: 14px; padding: 56px 96px 112px;
      color: light-dark(#1f2328, #e6edf3); font: 400 21px/1.4 var(--sans); }
    .sb * { box-sizing: border-box; }
    .sb.sb-t-hero { --ac: light-dark(#374bbb, #7b8ae0); }
    .sb.sb-t-teal { --ac: light-dark(#0b6b71, #5fd3d9); }
    .sb.sb-t-green { --ac: light-dark(#116329, #56d364); }
    .sb.sb-t-amber { --ac: light-dark(#875a00, #e3b341); }
    .sb .sb-top { display: flex; align-items: center; justify-content: space-between; gap: 24px; }
    .sb .sb-kick { margin: 0; color: var(--ac); font: 500 20px/1.2 var(--mono); letter-spacing: .08em; text-transform: uppercase; }
    .sb .sb-tags { display: flex; flex: none; gap: 8px; }
    .sb .sb-tag { padding: 5px 10px; border: 1px solid light-dark(#d0d7de, #30363d); border-radius: 6px;
      background: light-dark(#ffffffe6, #151b23e0); color: light-dark(#59636e, #8b949e);
      font: 500 14px/1 var(--mono); letter-spacing: .06em; text-transform: uppercase; }
    .sb .sb-tag.sb-tag-draft { border-color: var(--ac); color: var(--ac); }
    .sb .sb-h { margin: 0; font: 700 54px/1.1 var(--display); }
    .sb h1.sb-h { font-size: 72px; }
    .sb .sb-sub { margin: 0; color: light-dark(#59636e, #8b949e); font: 400 34px/1.3 var(--sans); }
    .sb .sb-thesis { margin: 0; max-width: 1640px; font: 400 26px/1.4 var(--sans); }
    .sb .sb-grid { flex: 1 1 auto; min-height: 0; display: grid; grid-template-columns: 1.3fr 1fr; gap: 40px; align-items: start; }
    .sb .sb-beats { margin: 0; padding: 0 0 0 1.4em; display: flex; flex-direction: column; gap: 10px; }
    .sb .sb-beats li { padding: 4px 10px; border-radius: 6px; }
    .sb .sb-beats li::marker { color: var(--ac); font-family: var(--mono); }
    .sb .sb-beats .cr-reveal-item.cr-reveal-future { opacity: .5; transform: none; }
    .sb.sb-dense { font-size: 19px; }
    .sb .sb-side { display: flex; flex-direction: column; gap: 14px; min-width: 0; }
    .sb .sb-box { padding: 14px 18px; border: 1px solid light-dark(#d0d7de, #30363d); border-radius: 10px;
      background: light-dark(#ffffffe6, #151b23e0); font-size: 17px; line-height: 1.4; }
    .sb .sb-box-t { margin: 0 0 8px; color: var(--ac); font: 500 14px/1.2 var(--mono); letter-spacing: .08em; text-transform: uppercase; }
    .sb .sb-box p { margin: 0; }
    .sb .sb-box dl { margin: 0; display: grid; grid-template-columns: max-content 1fr; gap: 6px 14px; }
    .sb .sb-box dt { color: light-dark(#59636e, #8b949e); font: 500 15px/1.55 var(--mono); }
    .sb .sb-box dd { margin: 0; }
    .sb .sb-box ul { margin: 0; padding-left: 1.2em; display: flex; flex-direction: column; gap: 6px; }
    .sb[data-sb-phase="limits"] .sb-screen { display: none; }
    .sb:not([data-sb-phase="limits"]) .sb-limits { display: none; }
    .sb .sb-strip { display: flex; flex-wrap: wrap; align-items: center; gap: 8px 10px; }
    .sb .sb-strip-t { margin-right: 4px; color: light-dark(#59636e, #8b949e); font: 500 14px/1 var(--mono); letter-spacing: .08em; text-transform: uppercase; }
    .sb .sb-chip, .sb .sb-panel { display: inline-flex; align-items: center; gap: 8px; max-width: 520px; padding: 5px 10px;
      border: 1px solid light-dark(#d0d7de, #30363d); border-radius: 6px; background: light-dark(#ffffffe6, #151b23e0);
      color: inherit; font-size: 16px; line-height: 1.3; text-decoration: none; }
    .sb .sb-panel { padding-left: 4px; }
    .sb .sb-chip-t, .sb .sb-panel-t { overflow: hidden; white-space: nowrap; text-overflow: ellipsis; }
    .sb .sb-badge { flex: none; color: light-dark(#59636e, #8b949e); font: 500 14px/1 var(--mono); }
    .sb .sb-chip.cr-reveal-lit, .sb .sb-panel.cr-reveal-lit { border-color: var(--ac);
      background: color-mix(in srgb, var(--ac) 18%, light-dark(#ffffff, #151b23)); }
    .sb :is(.sb-chip, .sb-panel).cr-reveal-lit .sb-badge { color: light-dark(#59636e, #b1bac4); }
    .sb .sb-more { color: light-dark(#59636e, #8b949e); font-size: 16px; }
    /* Band headers. The runtime fits tile titles, and lifts the tile row towards the heading, by setting a value and
       measuring at once; motion-off (Q, ?motion=0, the verify tools) gives every element a 1 ms transition, so those
       reads see the old value: titles shrink to the 60% floor, and each refit flips the row's lift (70 px, then 13 px
       on Features). And a one-line title's glyphs overflow its 1.15 line box, which the fit counts as overflow;
       give every row the slack the runtime gives rows of many tiles. */
    .bh-row:not(.many) .bh-t { padding-bottom: .2em; margin-bottom: -.2em; }
    html.motion-off :is(.bh-row, .bh-t, .bh-head h2, .bh-sub, .bh-q) { transition: none !important; }
    /* Markdown excerpts in evidence panels are prose: wrap their lines at the panel's edge instead of leaving them to a
       sideways scroll (YAML keeps its layout), and widen the number column to four digits. The runtime renames its
       classes to cr-*. */
    .cr-evd-code[aria-label^="Markdown excerpt"] .cr-evd-l { grid-template-columns: 5.2ch 2ch minmax(0, 1fr); white-space: pre-wrap; }
    .cr-evd-code[aria-label^="Markdown excerpt"] .cr-evd-n { white-space: nowrap; }
    .cr-evd-code[aria-label^="Markdown excerpt"] .cr-evd-l > :last-child { overflow-wrap: anywhere; }
    /* Idle Show evidence buttons: the runtime draws them in #8b949e at opacity .55, under the 3:1 a control's icon needs
       (WCAG 1.4.11) on every band in both themes. Draw them opaque in the muted ink, with a quieter border; hover,
       focus and the slot pill keep the runtime's look, and a slide's own rule (more specific) still restyles them. */
    .slide .cr-evb:where(:not(.cr-evb-slot, .cue, :hover, :focus-visible)) { opacity: 1; color: light-dark(#59636e, #8b949e);
      border-color: light-dark(#8c959f, #6e7681); }
  `;
  // ---------- theme ----------
  // Z3 blue #374bbb (hue 231°; the Z3 Guide's stylesheet and resources/icon.jpg) and its ramp at 62% saturation.
  // One indigo canvas with a fine grid (token tapes, dense cells) for every band; band accents vary by meaning.
  // Body #e6edf3 keeps at least 11.7:1 and muted #8b949e at least 4.5:1 on the base plus each glow.
  const CANVAS = {
    base: [8, 11, 28],
    pal: ["#111738", "#0d1430", "#141c44", "#0f163a"],
    grid: [155, 165, 221, 0.03, 0.07],
    pattern: "grid",
    cell: 24,
    ang: 0,
    glow: 0.8,
    drift: 0.6,
  };
  // Header, icon and map colour (6.1:1 on the base); Z3 blue (fills only); gradient tint; deep tone.
  const HERO = ["#7b8ae0", "#374bbb", "#d6daf5", "#1c265e"];
  // Accents by meaning: teal for the facet and regex bands, green for proofs and Lean, amber for history and the whole.
  const TEAL = ["#5fd3d9", "#25bac2", "#c8f1f3", "#0f4f53"];
  const GREEN = ["#56d364", "#2ea043", "#c6f6cf", "#1b4721"];
  const AMBER = ["#e3b341", "#bb8009", "#f8e3a1", "#5a3b06"];
  const THEME = {
    title: { ...CANVAS, accent: HERO, prog: [0] },
    features: { ...CANVAS, accent: HERO, prog: [0] },
    setting: { ...CANVAS, accent: AMBER, prog: [0] },
    inspiration: { ...CANVAS, accent: HERO, prog: [0] },
    "into-nseq": { ...CANVAS, accent: HERO, prog: [0] },
    "search-core": { ...CANVAS, accent: HERO, prog: [0] },
    facets: { ...CANVAS, accent: TEAL, prog: [0] },
    "regex-engine": { ...CANVAS, accent: TEAL, prog: [0] },
    proofs: { ...CANVAS, accent: GREEN, prog: [0] },
    lean: { ...CANVAS, accent: GREEN, prog: [0] },
    closing: { ...CANVAS, accent: AMBER, prog: [0] },
    finale: { ...CANVAS, accent: HERO, prog: [0] },
  };
  // Data-only looks: T / Shift+T cycle them, ?skin=<name> picks one; the first is the default.
  const SKINS = {
    nseq: {
      title: "nseq",
      summary: "Z3 blue on a deep indigo canvas with a fine grid",
      dark: CANVAS,
      tokens: { "--ui-accent": "#7b8ae0", "--ui-bg": "#111738cc", "--surface": "#151a32" },
      lightTokens: { "--ui-accent": "#374bbb", "--surface": "#ffffff" },
    },
    // Neutral fallback for projectors and print: the Cracktro starter's GitHub-green look on every band.
    night: {
      title: "Night",
      summary: "the Cracktro starter look: green accents over a square grid on a green-black canvas",
      dark: {
        base: [9, 14, 12],
        pal: ["#0a3d1f", "#0a2e1a", "#06331a", "#0b3a24"],
        grid: [140, 242, 166, 0.03, 0.075],
        pattern: "grid",
        cell: 40,
        ang: 0,
        glow: 1,
        drift: 1,
        accent: ["#5fed83", "#0fbf3e", "#bfffd1", "#08872b"],
      },
      tokens: { "--ui-accent": "#3fb950" },
      lightTokens: { "--ui-accent": "#1a7f37" },
    },
  };
  // ---------- bands ----------
  // The runtime renders each header before its band's first slide; slides.md lists the headers too, so their captions have a home.
  const BANDS = {
    features: {
      title: "Features",
      subtitle: "Its place in Z3, the search tree, regexes, clauses and checks",
      id: "features",
      question: "What is nseq, and what can it do?",
      icon: "star",
    },
    setting: {
      title: "The setting",
      subtitle: "History, builders, reports and the component map",
      id: "the-setting",
      question: "Where does nseq come from, and where does it stand?",
      icon: "calendar",
    },
    "into-nseq": {
      title: "Into nseq",
      subtitle: "Solver selection, intake, axioms, lengths and models",
      id: "into-nseq",
      question: "What happens between asserting a string constraint and getting back a clause or a model?",
      icon: "globe",
    },
    "search-core": {
      title: "Search core",
      subtitle: "The engine every facet plugs into",
      id: "search-core",
      question: "How does one search tree decide, and what does a refutation leave behind?",
      icon: "branch",
    },
    facets: {
      title: "Word facets",
      subtitle: "The constraint modules that plug into the tree",
      id: "word-facets",
      question: "What does each facet contribute to the shared search?",
      icon: "tasklist",
    },
    "regex-engine": {
      title: "Regex engine",
      subtitle: "Memberships decided by derivatives, abstractions and views",
      id: "regex-engine",
      question: "How does nseq decide that a string is, or cannot be, in a regular language?",
      icon: "tag",
    },
    proofs: {
      title: "Proofs",
      subtitle: "Proof DAGs, side conditions and the certificate gap",
      id: "proofs",
      question: "When nseq says unsat with proofs on, what can someone else check?",
      icon: "shieldCheck",
    },
    lean: {
      title: "Lean",
      subtitle: "The walk invariant, the regex models and the library's growth",
      id: "lean",
      question: "What does the Lean library prove about nseq, and what does it leave out?",
      icon: "lock",
    },
    closing: {
      title: "The whole",
      subtitle: "A fact's path, the guardrails and the totals",
      id: "the-whole",
      question: "Does it hold together?",
      icon: "check",
    },
  };
  // Bands of a single slide have no header; the map and the progress bar use these labels.
  const solo = { title: "Title", inspiration: "Inspiration", finale: "Finale" };
  // Named tours (map, or #<slide>&tour=<name>): a short walk, the full deck, the architecture bands and the certification story.
  const TOURS = {
    short: {
      title: "Short tour",
      summary: "One stop per band, from the features to the open problems",
      slides: [
        "title",
        "what-is-nseq",
        "feature-one-tree",
        "three-eras",
        "nseq-inventory",
        "inspiration-one-search",
        "query-flow",
        "search-tree",
        "word-equations",
        "monadic-decomposition",
        "proof-audit",
        "lean-walk-invariant",
        "handoffs",
        "open-problems",
      ],
    },
    full: {
      title: "Full tour",
      summary: "Every band in deck order, from the title to the finale",
      bands: [
        "title",
        "features",
        "setting",
        "inspiration",
        "into-nseq",
        "search-core",
        "facets",
        "regex-engine",
        "proofs",
        "lean",
        "closing",
        "finale",
      ],
    },
    architecture: {
      title: "Architecture",
      summary: "How a query enters nseq, the search core, the facets and the regex engine",
      bands: ["into-nseq", "search-core", "facets", "regex-engine"],
    },
    certification: {
      title: "Certification",
      summary: "The proof DAG, its audit, the certificate gap and the Lean library",
      slides: ["proof-dag", "proof-audit", "certificate-gap", "lean-walk-invariant", "lean-regex-models", "lean-growth"],
    },
  };
  // ---------- storyboard ----------
  // A storyboard card: kicker and status tags, heading, thesis, stepped beats, the planned interaction and screen, the limits
  // (the last step, in place of the screen), and the sources and evidence panels each beat cites (lit while it is current).
  const TONE = {
    title: "hero",
    features: "hero",
    setting: "amber",
    inspiration: "hero",
    "into-nseq": "hero",
    "search-core": "hero",
    facets: "teal",
    "regex-engine": "teal",
    proofs: "green",
    lean: "green",
    closing: "amber",
    finale: "hero",
  };
  const storyboardKit = ({ h, reveal }) => (group, d) => {
    const nb = d.beats.length;
    const classes = ["slide", "sb", `sb-t-${TONE[group] || "hero"}`];
    if (d.dense) classes.push("sb-dense");
    if (d.cls) classes.push(d.cls);
    const muted = text => h("span", { class: "sb-tag" }, text);
    const pairs = rows => h("dl", {}, rows.map(([k, v]) => [h("dt", {}, k), h("dd", {}, v)]));
    const boxTitle = text => h("p", { class: "sb-box-t" }, text);
    const panes = [h("div", { class: "sb-scr", "data-k": "0" }, boxTitle("Planned screen"), pairs(d.intro))];
    d.beats.forEach((b, k) => {
      if (b.visual) panes.push(h("div", { class: "sb-scr", "data-k": String(k + 1), hidden: true }, boxTitle(`Beat ${k + 1} of ${nb} · on screen`), h("p", {}, b.visual)));
    });
    const interaction = d.live
      ? h("div", { class: "sb-box sb-int" }, boxTitle("Interaction · live"), pairs([["Lever", d.live.lever], ["Observable", d.live.observable], ["Prediction", d.live.prediction]]))
      : h("div", { class: "sb-box sb-int" }, boxTitle("Interaction · quiet"), h("p", {}, d.quiet));
    const limits = h("div", { class: "sb-box sb-limits", "data-step": String(nb + 1) }, boxTitle("Limits: what this slide must not claim"), h("ul", {}, d.limits.map(t => h("li", {}, t))));
    const chip = c => {
      const attrs = { class: "sb-chip" };
      if (c.tip) attrs.title = c.tip;
      if (c.lit) attrs["data-lit"] = c.lit;
      if (c.ev) attrs["data-ev"] = c.ev;
      if (c.href) Object.assign(attrs, { href: c.href, target: "_blank", rel: "noopener" });
      return h(c.href ? "a" : "span", attrs, h("span", { class: "sb-chip-t" }, c.label), h("span", { class: "sb-badge" }, c.badge));
    };
    // Each stub builds its panel button with CracktroDeck.evidence({ ... }) on an inline literal, so refresh/evidence.mjs checks the excerpt.
    const panel = p => h("span", { class: "sb-panel", "data-lit": p.lit }, p.button, h("span", { class: "sb-panel-t" }, p.title));
    const strips = [];
    if (d.chips.length) strips.push(h("div", { class: "sb-strip" }, h("span", { class: "sb-strip-t" }, d.strip || "Sources"), d.chips.map(chip), d.more ? h("span", { class: "sb-more" }, `+${d.more} more on file`) : null));
    if (d.panels.length) strips.push(h("div", { class: "sb-strip" }, h("span", { class: "sb-strip-t" }, "Panels"), d.panels.map(panel)));
    const heading = d.title ? [h("h1", { class: "sb-h" }, d.heading), h("p", { class: "sb-sub" }, d.sub)] : h("h2", { class: "sb-h" }, d.heading);
    const tags = h("div", { class: "sb-tags" }, h("span", { class: "sb-tag sb-tag-draft" }, "Storyboard draft"), muted(d.status), muted(d.live ? "Live" : "Quiet"));
    const beats = h("ol", { class: "sb-beats" }, d.beats.map((b, k) => h("li", { "data-step": String(k + 1) }, b.text)));
    const side = h("div", { class: "sb-side" }, interaction, h("div", { class: "sb-box sb-screen" }, panes), limits);
    const el = h("section", { class: classes.join(" ") }, h("div", { class: "sb-top" }, h("p", { class: "sb-kick" }, d.kick), tags), heading, h("p", { class: "sb-thesis" }, d.thesis), h("div", { class: "sb-grid" }, beats, side), strips);
    // Step 0 shows the planned screen, step k (1..nb) beat k and its visual, step nb + 1 the limits.
    const onStep = i => {
      el.dataset.sbPhase = i === 0 ? "intro" : i <= nb ? "beats" : "limits";
      const want = panes.some(p => p.dataset.k === String(i)) ? String(i) : "0";
      for (const p of panes) p.hidden = p.dataset.k !== want;
    };
    const r = reveal(el, nb + 1, { onStep, describe: [...d.beats.map(b => b.text), "Limits: what this slide must not claim"] });
    return { el, hooks: { enter: r.enter, still: r.still, steps: r.steps, onNext: r.onNext, onPrev: r.onPrev, describe: r.describe } };
  };
  window.CracktroDeck.create({
    scheme: "auto",
    width: 1920,
    height: 1080,
    css,
    themes: THEME,
    skins: SKINS,
    bands: BANDS,
    tours: TOURS,
    solo,
    last: "finale",
    type: {
      sans: '"Mona Sans", -apple-system, "Segoe UI", sans-serif',
      mono: '"Monaspace Neon", ui-monospace, Menlo, monospace',
      faces: [
        { family: "Mona Sans", src: 'url("fonts/MonaSansVF.woff2") format("woff2")', weight: "200 900", stretch: "100% 125%", display: "block" },
        { family: "Monaspace Neon", src: 'url("fonts/MonaspaceNeonVF.woff") format("woff")', weight: "200 800", display: "block" },
      ],
    },
    captions: window.CracktroCaptions,
    voice: window.CracktroVoice,
    kit: services => ({ TITLE, storyboard: storyboardKit(services) }),
  });
})();
