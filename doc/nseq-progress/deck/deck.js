// Minimal authoring skeleton: edit this file and the matching sections of the canonical slide list together.
// Rerunning scaffold.mjs updates engine files but preserves this talk, even without --minimal.
(() => {
  const TITLE = "nseq: Z3's sequence solver";
  const css = `
    .minimal { display: grid; align-content: center; gap: 36px; padding: 140px; color: #f0f6fc;
      font: 400 40px/1.4 var(--sans); }
    .minimal h1, .minimal h2 { margin: 0; font: 700 100px/1.1 var(--display); }
    .minimal p { margin: 0; max-width: 1400px; color: #c9d1d9; }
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
  const THEME = {
    intro: { ...CANVAS, accent: HERO, prog: [0] },
    story: { ...CANVAS, accent: HERO, prog: [0] },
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
  window.CracktroDeck.create({
    scheme: "auto",
    width: 1920,
    height: 1080,
    css,
    themes: THEME,
    skins: SKINS,
    // The runtime inserts this header before the first slide in the story band.
    bands: { story: ["Your story", "Replace this band with your first chapter", "your-story"] },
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
    kit: () => ({ TITLE }),
  });
})();
