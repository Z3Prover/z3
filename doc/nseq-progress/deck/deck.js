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
  const theme = {
    base: [9, 14, 12],
    pal: ["#0a3d1f", "#0a2e1a", "#06331a", "#0b3a24"],
    grid: [140, 242, 166, 0.03, 0.075],
    accent: ["#5fed83", "#0fbf3e", "#bfffd1", "#08872b"],
    cell: 40,
    ang: 0,
    prog: [0],
  };
  window.CracktroDeck.create({
    scheme: "auto",
    width: 1920,
    height: 1080,
    css,
    themes: { intro: theme, story: theme, finale: theme },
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
