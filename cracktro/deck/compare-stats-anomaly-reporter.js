// Bugs: runs every 12 hours, looks back 30, so windows overlap and nothing falls between runs.
window.CracktroDeck.slide({
  id: "compare-stats-anomaly-reporter",
  css: `
    .z3-tl { width: 100%; height: auto; }
    .z3-tl .ax { stroke: #6e7681; stroke-width: 3; }
    .z3-tl .tk { fill: #9198a1; font: 500 24px var(--mono); text-anchor: middle; }
    .z3-tl .w { fill: color-mix(in srgb, var(--ac) 22%, transparent); stroke: var(--ac); stroke-width: 3; }
    .z3-tl .r { fill: var(--ac); }
    .z3-tl .wl { fill: #f0f6fc; font: 500 24px var(--sans); }
  `,
  build: ({ h, head, em, steps, stepped }) => {
    const x = t => 80 + t * 25;
    let g = `<line class="ax" x1="80" y1="300" x2="${x(60)}" y2="300"/>`;
    for (let t = 0; t <= 60; t += 12) g += `<text class="tk" x="${x(t)}" y="345">${t} h</text>`;
    [30, 42, 54].forEach((t, i) => {
      const y = 40 + i * 80;
      g += `<g data-step="${i}"><rect class="w" x="${x(t - 30)}" y="${y}" width="${x(t) - x(t - 30)}" height="56" rx="10"/><circle class="r" cx="${x(t)}" cy="300" r="12"/><text class="wl" x="${x(t - 30) + 16}" y="${y + 37}">run at ${t} h reads ${t - 30}–${t} h</text></g>`;
    });
    const el = h("section", { class: "slide ct bugs" },
      head("compare-stats-anomaly-reporter", ["Every 12 hours, ", em("look back 30")], "Overlapping windows, so a transient failure between runs is still seen."),
      h("svg", { class: "z3-tl", viewBox: "0 0 1680 370", role: "img", "aria-label": "Timeline: runs every 12 hours, each reading the previous 30 hours, so windows overlap.", innerHTML: g }),
      h("p", { class: "ct-src" }, "Each run opens a discussion of bugs, crashes and anomalies; close-older-discussions keeps only the newest.")
    );
    const st = steps(el, 2);
    return {
      id: "compare-stats-anomaly-reporter", group: "bugs", el,
      notes: "What: The cron is every 12 hours, but the prompt asks for the last 30 hours of benchmark statistics, on purpose, so windows overlap. Each run posts a discussion of bugs, crashes and anomalies, and close-older-discussions leaves only the latest open.\nWhy: Scheduled agents can miss events between runs; overlap is the cheap fix, and closing old threads stops the duplicates piling up.\nWhen: Press → to add each run's window.",
      ...stepped(st),
    };
  },
});
