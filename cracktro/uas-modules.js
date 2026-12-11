// Built-in UAS explorer modules: composable timeline tracks and the views that consume the shared replay state.
// Every module is registered through CracktroUASExplorer.register(); none is known to the explorer core or the
// replay engine, so a new module is one more register() call (see ../uas-explorer.md, "Writing a module").
// Load order: sim.js, uas.js, uas-explorer.js, then this file. Node: require("./uas-modules.js").
(function (root, factory) {
  const api = factory(root);
  if (typeof module === "object" && module.exports) module.exports = api;
  else root.CracktroUASModules = api;
})(typeof globalThis !== "undefined" ? globalThis : this, function (root) {
  "use strict";
  /** @type {any} */
  const X = typeof module === "object" && module.exports ? require("./uas-explorer.js") : root.CracktroUASExplorer;
  if (!X) throw new Error("engine/uas-modules.js needs engine/uas-explorer.js (window.CracktroUASExplorer) loaded first");
  const { fmt, clamp, scale, shape, detailed, playhead, prov, ref, itemRef, treemap, packRows, PALETTE } = X;
  // Rendering builds DOM nodes, never markup: E (HTML) and S (SVG) describe nodes, fill() creates them in the pane.
  const { E, S, fill, marks } = X.dom;

  // ---------- shared drawing helpers ----------
  const GUTTER = 150; // lane label column in timeline-like views
  const cap = (/** @type {any} */ st, /** @type {string} */ id) => (st?.capabilities || []).find((/** @type {any} */ c) => c.id === id);
  const supported = (/** @type {any} */ st, /** @type {string[]} */ ids) => ids.some(id => cap(st, id)?.supported);
  /** available(): true when any listed capability is supported by the recording, else the reason shown to the audience. */
  const needs = (/** @type {string[]} */ ...ids) => (/** @type {any} */ st) => supported(st, ids) || `Not in this recording: ${ids.map(id => cap(st, id)?.label || id).join(" or ")}.`;
  const n = (/** @type {any} */ v) => (typeof v === "number" && Number.isFinite(v) ? v : null);
  const sum = (/** @type {any[]} */ xs, /** @type {(x: any) => any} */ f) => xs.reduce((a, x) => a + (n(f(x)) || 0), 0);
  const r1 = (/** @type {number} */ v) => Math.round(v * 10) / 10;
  /** An inspectable mark: roving-focus item in a lane (Enter inspects; arrows move). `extra` adds attributes. */
  const item = (/** @type {string} */ r, /** @type {string} */ label, /** @type {any} */ inner, /** @type {Record<string, any> | null} */ extra = null) =>
    r ? S("g", { "data-ref": r, tabindex: "-1", role: "button", "aria-label": label ?? "", ...extra }, inner, S("title", null, label))
      : S("g", { ...extra }, inner, S("title", null, label));
  /** A list row that inspects on Enter: the button role sits on an inner block so the list keeps valid <li> children. */
  const listButton = (/** @type {any} */ r, /** @type {any[]} */ ...kids) => E("li", null, E("span", { "data-ref": r ?? "", tabindex: "-1", role: "button", style: "display:block" }, ...kids));
  const glyphAt = (/** @type {string} */ kind, /** @type {number} */ x, /** @type {number} */ y, /** @type {number} */ r, /** @type {string} */ paint, cls = "") =>
    S("path", { class: cls, d: shape(kind, r), transform: `translate(${r1(x)} ${r1(y)})`, fill: kind === "cross" ? "none" : paint, stroke: kind === "cross" ? paint : "rgba(0,0,0,.55)", "stroke-width": kind === "cross" ? 2.5 : 1 });
  /** Hollow, dotted mark: the observation exists but the measured value is unavailable. */
  const missingAt = (/** @type {number} */ x, /** @type {number} */ y, r = 4) => S("circle", { cx: r1(x), cy: r1(y), r, fill: "none", stroke: "currentColor", "stroke-dasharray": "2 2", opacity: ".7" });
  /** A labelled SVG of w × h holding `kids`. */
  const svgEl = (/** @type {number} */ w, /** @type {number} */ h, /** @type {string} */ label, /** @type {any[]} */ ...kids) =>
    S("svg", { viewBox: `0 0 ${w} ${h}`, width: w, height: h, role: "group", "aria-label": label }, ...kids);
  const note = (/** @type {any[]} */ ...kids) => E("p", { class: "uasx-note" }, ...kids);
  const thead = (/** @type {string[]} */ ...cols) => E("thead", null, E("tr", null, cols.map(c => E("th", null, c))));
  const ARROW = S("defs", null, S("marker", { id: "uasx-arrow", viewBox: "0 0 8 8", refX: 7, refY: 4, markerWidth: 7, markerHeight: 7, orient: "auto" }, S("path", { d: "M0,0L8,4L0,8Z", fill: "currentColor" })));
  const STEPS = [1, 2, 5, 10, 15, 30, 60, 120, 300, 600, 900, 1800, 3600, 7200].map(s => s * 1000);
  /** Time ticks for [a, b] across [x0, x1]; labels are recording clock time. */
  function axis(/** @type {any} */ ctx, /** @type {number} */ x0, /** @type {number} */ x1, /** @type {number} */ y, /** @type {number} */ h) {
    const [a, b] = ctx.range, x = scale([a, b], [x0, x1]);
    const want = Math.max(2, Math.floor((x1 - x0) / 110));
    const step = STEPS.find(s => (b - a) / s <= want) || STEPS[STEPS.length - 1];
    const out = [];
    for (let t = Math.ceil(a / step) * step; t <= b; t += step) {
      const px = r1(x(t));
      out.push(S("line", { x1: px, x2: px, y1: y, y2: y + h, stroke: "currentColor", opacity: ".12" }),
        S("text", { class: "dim mono", x: px + 3, y: y + 12 }, b - a < 20e3 ? `${(t / 1000).toFixed(1)}s` : fmt.clock(t)));
    }
    return out;
  }
  /** Aggregated bins: hatched bars (never confused with individual observations); click zooms into the bin. */
  function binBars(/** @type {any[]} */ bins, /** @type {(t: number) => number} */ x, /** @type {number} */ y, /** @type {number} */ h, /** @type {(b: any) => number} */ val, /** @type {any} */ unit) {
    const max = Math.max(1e-9, ...bins.map(val));
    return bins.filter(b => val(b) > 0).map(b => {
      const v = val(b), bh = Math.max(2, (v / max) * (h - 4)), x0 = x(b.t0), w = Math.max(1.5, x(b.t1) - x0 - 1);
      return S("rect", { class: "agg", x: r1(x0), y: r1(y + h - bh), width: r1(w), height: r1(bh), "data-zoom": `${Math.floor(b.t0)},${Math.ceil(b.t1)}` },
        S("title", null, `Aggregated ${fmt.clock(b.t0)}–${fmt.clock(b.t1)}: ${b.count} item(s), ${unit === "count" ? `${b.count}` : unit(v)}. Click to zoom in.`));
    });
  }
  /** Common query pair for a lane: individual items (significance-limited) and density bins over the visible range. */
  function laneQueries(/** @type {any} */ ctx, /** @type {string} */ from, /** @type {any} */ where = {}, /** @type {any} */ measures = undefined, cumulative = false) {
    const w = ctx.where(from, where);
    return {
      items: { from, where: w, range: ctx.range, items: { limit: ctx.budget } },
      bins: { from, where: w, range: ctx.range, bins: { n: ctx.binsN, cumulative }, measures, items: false },
    };
  }
  const topSig = (/** @type {any[]} */ xs, /** @type {number} */ k) => [...xs].sort((a, b) => (b.sig || 0) - (a.sig || 0)).slice(0, k);
  /** Text for a track whose data could not be queried. */
  const errText = (/** @type {any} */ data) => Object.values(data || {}).find((/** @type {any} */ r) => r?.error)?.error;

  /**
   * Track factory. Most tracks are "which items of one collection matter, and how is one drawn":
   * spec = { id, label, glyph, from, where(ctx), categories, fields, value?(x) (bars), unit?(v), measure?, mark(x, ctx) ->
   * { kind, fill, r?, label }, interval? (draw t..t1), describe(res, ctx), zoom, missing, available, ... }.
   * Individual marks when the visible items fit the budget; otherwise hatched density/measure bins plus the most
   * significant individual observations, so aggregation never hides the outliers the story is about.
   * lane(data, ctx, box) returns one SVG <g> node description (see X.dom) for the timeline to place.
   */
  function track(/** @type {any} */ spec) {
    const m = {
      kind: "track",
      representations: spec.representations || [spec.value ? "bars" : spec.interval ? "intervals" : "marks", "density bins"],
      interactions: spec.interactions || ["inspect", "zoom to bin", "keyboard lane navigation"],
      lifecycle: "stateless: returns SVG nodes; no timers, listeners or workers",
      zoom: spec.zoom || { run: "density bins + top outliers", phase: "density bins + top outliers", turn: "individual marks when they fit", event: "individual marks" },
      missing: spec.missing || "Hidden with a reason when the recording lacks the category; hollow dotted marks where a value is unavailable.",
      ...spec,
      query: spec.query || ((/** @type {any} */ ctx) => laneQueries(ctx, spec.from, spec.where ? spec.where(ctx) : {}, spec.measure ? { v: spec.measure } : undefined)),
      lane(/** @type {any} */ data, /** @type {any} */ ctx, /** @type {any} */ box) {
        const res = data.items || { total: 0, items: [] }, bins = data.bins?.bins || [];
        const x = scale(ctx.range, [box.x0, box.x1]), y = box.y + 18, h = box.h - 22;
        const indiv = detailed(res, ctx);
        const body = [];
        if (!indiv) body.push(binBars(bins, x, y, h, spec.measure ? (b => b.measures.v?.value || 0) : (b => b.count), spec.measure ? spec.unit || String : "count"));
        const items = indiv ? res.items : topSig(res.items || [], Math.min(12, Math.round(ctx.budget / 8)));
        const vmax = spec.value ? Math.max(1e-9, ...items.map((/** @type {any} */ i) => n(spec.value(i)) || 0)) : 1;
        const span = (/** @type {any} */ i) => { const a = i.t0 ?? i.t ?? i.start ?? 0; return [a, Math.max(a, i.t1 ?? (i.t0 != null ? i.t : null) ?? i.end ?? a)]; };
        const rows = spec.interval && (box.expanded || spec.from === "sessions") ? packRows(items.map((/** @type {any} */ i) => { const [a, b] = span(i); return { a, b }; }), box.expanded ? 8 : 4) : null;
        items.forEach((/** @type {any} */ it, /** @type {number} */ k) => {
          const mk = spec.mark(it, ctx), r = itemRef(spec.from, it), [ta, tb] = span(it), px = x(spec.interval ? ta : it.t ?? ta);
          let inner;
          if (spec.interval) {
            const rh = rows ? Math.max(4, h / rows.count - 2) : Math.min(14, h);
            const ry = rows ? y + rows.rows[k] * (rh + 2) : y + (h - rh) / 2;
            const w = Math.max(3, x(tb) - px);
            inner = [S("rect", { x: r1(px), y: r1(ry), width: r1(w), height: r1(rh), rx: 2, fill: mk.fill, ...(mk.dash ? { "stroke-dasharray": "3 2", stroke: "currentColor", "fill-opacity": ".35" } : { stroke: "rgba(0,0,0,.4)" }) }),
              mk.kind && mk.kind !== "bar" ? glyphAt(mk.kind, px, ry + rh / 2, 4, "currentColor") : null];
          } else if (spec.value) {
            const v = n(spec.value(it));
            inner = v == null ? missingAt(px, y + h - 5) : [S("rect", { x: r1(px - 2), y: r1(y + h - Math.max(2, (v / vmax) * h)), width: 4, height: r1(Math.max(2, (v / vmax) * h)), fill: mk.fill, stroke: "rgba(0,0,0,.4)", "stroke-width": ".5" }),
              mk.kind ? glyphAt(mk.kind, px, y + h - Math.max(2, (v / vmax) * h) - 6, 4, mk.fill) : null];
          } else inner = glyphAt(mk.kind || "circle", px, y + h / 2, mk.r || 6, mk.fill);
          body.push(item(r, mk.label, inner, it.flag ? { "data-flag": "1" } : null));
        });
        const desc = m.describe(data, ctx);
        return S("g", { "data-lane": spec.id, tabindex: "0", role: "group", "aria-label": `${spec.label}: ${desc}` },
          S("rect", { class: "lane-bg", "data-brush": true, x: 0, y: box.y, width: box.x1, height: box.h, fill: "transparent" }),
          S("line", { x1: 0, x2: box.x1, y1: box.y + box.h, y2: box.y + box.h, stroke: "currentColor", opacity: ".1" }),
          S("text", { x: 4, y: box.y + 15 }, `${spec.glyph || ""} ${spec.label}`),
          S("text", { class: "dim mono", x: 4, y: box.y + 30 }, indiv ? `${res.total} shown` : `${res.total} · binned`),
          body);
      },
      render(/** @type {HTMLElement} */ el, /** @type {any} */ data, /** @type {any} */ ctx) {
        const w = ctx.width, h = 120;
        fill(el, svgEl(w, h, spec.label, axis(ctx, GUTTER, w - 8, 0, h), m.lane(data, ctx, { x0: GUTTER, x1: w - 8, y: 0, h, expanded: true }), playhead(ctx, GUTTER, w - 8, 0, h)));
      },
      describe(/** @type {any} */ data, /** @type {any} */ ctx) {
        const e = errText(data);
        if (e) return `could not query: ${e}`;
        const res = data.items || { total: 0, items: [] };
        return spec.describe(res, ctx, data);
      },
    };
    return m;
  }

  // ---------- timeline tracks ----------
  const BAD = "var(--uas-bad)", OK = "var(--uas-ok)", WARN = "var(--uas-warn)", HI = "var(--uas-hi)", FAINT = "var(--uas-faint)";
  const tok = (/** @type {any} */ v) => (v == null ? "unavailable" : fmt.tok(v));
  const callLabel = (/** @type {any} */ c, /** @type {any} */ ctx) => `${c.model || "unknown model"} call #${c.index} in ${ctx.sessionLabel(c.session)} · in ${tok(c.tokens?.input)}, out ${tok(c.tokens?.output)}, cached ${tok(c.tokens?.cacheRead)}${c.tokens?.reasoning != null ? `, reasoning ${tok(c.tokens.reasoning)}` : ""} · ${c.latencyMs != null ? fmt.ms(c.latencyMs) : "latency unavailable"} · ${c.cost?.value != null ? `${fmt.aic(c.cost.value)} (${c.cost.kind})` : "cost unavailable"}`;
  const toolLabel = (/** @type {any} */ x, /** @type {any} */ ctx) => `${x.name}${x.server ? ` on ${x.server}` : ""} in ${ctx.sessionLabel(x.session)} · ${x.ok === false ? "failed" : x.ok ? "ok" : "outcome unknown"} · args ${x.args?.chars != null ? fmt.chars(x.args.chars) : "unavailable"}, result ${x.result?.chars != null ? fmt.chars(x.result.chars) : "unavailable"} · ${x.durationMs != null ? fmt.ms(x.durationMs) : "duration unavailable"}`;
  const biggest = (/** @type {any[]} */ xs, /** @type {(x: any) => any} */ f) => xs.reduce((a, x) => ((n(f(x)) || -1) > (n(f(a)) || -1) ? x : a), xs[0]);

  const TRACKS = [
    track({
      id: "sessions", label: "Agents & subagents", glyph: "⑂", from: "sessions", interval: true, defaultOn: true, weight: 1.4,
      categories: ["session", "delegation"], fields: ["sessions.start", "sessions.end", "sessions.parent", "sessions.model"],
      where: () => ({ kind: ["agent", "subagent"] }),
      zoom: { run: "lifetimes packed into concurrency rows", phase: "lifetimes", turn: "lifetimes", event: "lifetimes" },
      missing: "Sessions without a recorded end are drawn dashed (still open or truncated).",
      mark: (/** @type {any} */ s, /** @type {any} */ ctx) => ({ fill: s.model ? ctx.modelColor(s.model) : FAINT, dash: s.open, kind: s.kind === "subagent" ? "diamond" : "circle", label: `${s.kind} ${s.label} · ${fmt.clock(s.start)}–${s.open ? "open" : fmt.clock(s.end)} · ${s.model || "model unknown"} · ${s.metrics?.calls || 0} calls` }),
      describe: (/** @type {any} */ r) => `${r.total} agent session(s); ${r.items.filter((/** @type {any} */ s) => s.kind === "subagent").length} subagent(s) visible.`,
    }),
    track({
      id: "turns", label: "Turns & messages", glyph: "❝", from: "events", defaultOn: false,
      categories: ["turn"], fields: ["events.type", "events.t"], where: () => ({ cat: "turn" }), available: (/** @type {any} */ st) => (st?.categories || []).some((/** @type {any} */ c) => c.id === "turn" && c.count) || "No turn or message events in this recording.",
      mark: (/** @type {any} */ e, /** @type {any} */ ctx) => ({ kind: e.type.startsWith("user") ? "square" : "circle", fill: e.type.startsWith("user") ? HI : FAINT, r: 4, label: `${e.type} in ${ctx.sessionLabel(e.session)} at ${fmt.clock(e.t)}` }),
      describe: (/** @type {any} */ r) => `${r.total} turn and message event(s).`,
    }),
    track({
      id: "inference", label: "Inference calls", glyph: "◆", from: "calls", interval: true, defaultOn: true, weight: 1.2,
      categories: ["inference"], fields: ["calls.t0", "calls.t", "calls.model", "calls.cost"], available: needs("inference"),
      representations: ["latency intervals coloured and shaped by model", "density bins"],
      query: (/** @type {any} */ ctx) => laneQueries(ctx, "calls"),
      mark: (/** @type {any} */ c, /** @type {any} */ ctx) => ({ fill: ctx.modelColor(c.model), kind: c.flag ? "star" : ctx.modelShape(c.model), label: callLabel(c, ctx) }),
      describe: (/** @type {any} */ r, /** @type {any} */ ctx) => { const b = biggest(r.items, c => c.cost?.value); return `${r.total} inference call(s)${b?.cost?.value != null ? `; the most expensive visible is ${b.model} at ${fmt.clock(b.t)} (${fmt.aic(b.cost.value)})` : ""}.`; },
    }),
    track({
      id: "routing", label: "Model routing", glyph: "⇄", from: "routing", defaultOn: false,
      categories: ["routing"], fields: ["routing.from", "routing.to", "routing.fallback"], available: needs("routing", "transitions"),
      mark: (/** @type {any} */ x, /** @type {any} */ ctx) => ({ kind: x.fallback ? "triangle" : x.kind === "policy" ? "square" : "diamond", fill: x.fallback ? WARN : x.to ? ctx.modelColor(x.to) : FAINT, label: `${x.kind || "route"} ${x.from || "—"} → ${x.to || "—"}${x.fallback ? " (fallback)" : ""} · ${x.source || ""} in ${ctx.sessionLabel(x.session)}` }),
      describe: (/** @type {any} */ r) => `${r.total} routing decision(s)${r.items.some((/** @type {any} */ x) => x.fallback) ? ", including fallbacks" : ""}.`,
    }),
    track({
      id: "context", label: "Context window", glyph: "▤", from: "context", defaultOn: true,
      categories: ["context", "inference"], fields: ["context.tokens", "context.window"], available: needs("context"),
      value: (/** @type {any} */ p) => (p.window ? p.tokens / p.window : null),
      unit: fmt.pct, measure: ["max", "tokens"],
      representations: ["utilization bars (prompt tokens ÷ window)", "peak-token bins"],
      missing: "Calls without a known window are hollow dotted marks: tokens were measured, capacity was not.",
      mark: (/** @type {any} */ p, /** @type {any} */ ctx) => ({ fill: (p.tokens / (p.window || Infinity)) > 0.75 ? BAD : HI, label: `Context ${fmt.tok(p.tokens)}${p.window ? ` of ${fmt.tok(p.window)} (${fmt.pct(p.tokens / p.window)}, window from ${p.windowSource})` : " · window unavailable"} in ${ctx.sessionLabel(p.session)} at ${fmt.clock(p.t)}` }),
      describe: (/** @type {any} */ r) => { const b = biggest(r.items, p => (p.window ? p.tokens / p.window : null)); return b?.window ? `Peak visible context ${fmt.pct(b.tokens / b.window)} of window (${fmt.tok(b.tokens)}).` : `${r.total} context measurement(s).`; },
    }),
    track({
      id: "tokens", label: "Tokens", glyph: "Σ", from: "calls", defaultOn: false,
      categories: ["inference"], fields: ["calls.tokens.input", "calls.tokens.output", "calls.tokens.cacheRead"], available: needs("inference"),
      value: (/** @type {any} */ c) => c.tokens?.input, unit: fmt.tok, measure: ["sum", "tokens.input"],
      mark: (/** @type {any} */ c, /** @type {any} */ ctx) => ({ fill: ctx.modelColor(c.model), label: callLabel(c, ctx) }),
      describe: (/** @type {any} */ r) => `${fmt.tok(sum(r.items, c => c.tokens?.input))} input across ${r.items.length} visible call(s), ${fmt.tok(sum(r.items, c => c.tokens?.cacheRead))} served from cache.`,
    }),
    track({
      id: "cost", label: "Inference cost", glyph: "¤", from: "calls", defaultOn: true,
      categories: ["inference"], fields: ["calls.cost.value", "calls.cost.kind"], available: needs("cost"),
      value: (/** @type {any} */ c) => c.cost?.value, unit: fmt.aic, measure: ["sum", "cost.value"],
      missing: "Calls without recorded per-call AIC are hollow dotted marks; nothing is estimated from list prices.",
      mark: (/** @type {any} */ c, /** @type {any} */ ctx) => ({ fill: c.flag ? BAD : ctx.modelColor(c.model), kind: c.flag ? "star" : "", label: callLabel(c, ctx) }),
      describe: (/** @type {any} */ r) => { const m = r.items.filter((/** @type {any} */ c) => c.cost?.value == null).length; return `${fmt.aic(sum(r.items, c => c.cost?.value))} across ${r.items.length} visible call(s)${m ? `; ${m} without recorded cost` : ""}.`; },
    }),
    track({
      id: "mcp", label: "MCP & tool calls", glyph: "⧉", from: "tools", interval: true, defaultOn: true,
      categories: ["tool", "mcp"], fields: ["tools.name", "tools.server", "tools.t", "tools.t1", "tools.ok"], available: needs("tools", "mcp"),
      mark: (/** @type {any} */ x, /** @type {any} */ ctx) => ({ fill: x.ok === false ? BAD : x.server ? PALETTE[5] : FAINT, kind: x.ok === false ? "cross" : x.delegate ? "diamond" : "bar", dash: x.open, label: toolLabel(x, ctx) }),
      describe: (/** @type {any} */ r) => `${r.total} tool call(s); ${r.items.filter((/** @type {any} */ x) => x.ok === false).length} visible failure(s).`,
    }),
    track({
      id: "payloads", label: "MCP payload size", glyph: "⇲", from: "tools", defaultOn: false,
      categories: ["tool", "mcp"], fields: ["tools.result.chars", "tools.args.chars"], available: needs("tools", "largePayload"),
      value: (/** @type {any} */ x) => x.result?.chars, unit: fmt.chars, measure: ["sum", "result.chars"],
      representations: ["result-size bars (characters, measured before redaction)", "size bins"],
      missing: "Payload sizes are characters as measured before redaction; tools with no measurement are hollow dotted marks.",
      mark: (/** @type {any} */ x, /** @type {any} */ ctx) => ({ fill: x.flag ? BAD : PALETTE[5], kind: x.flag ? "star" : "", label: toolLabel(x, ctx) }),
      describe: (/** @type {any} */ r) => { const b = biggest(r.items, x => x.result?.chars); return b?.result?.chars != null ? `Largest visible response: ${b.name} returned ${fmt.chars(b.result.chars)}.` : `${r.total} tool call(s) without measured payloads.`; },
    }),
    track({
      id: "network", label: "Firewall & network", glyph: "⌁", from: "network", defaultOn: false,
      categories: ["network"], fields: ["network.host", "network.verdict"], available: needs("network", "blocked"),
      mark: (/** @type {any} */ x, /** @type {any} */ ctx) => ({ kind: x.verdict === "blocked" ? "cross" : "circle", fill: x.verdict === "blocked" ? BAD : OK, r: 5, label: `${x.method || ""} ${x.host} · ${x.verdict}${x.status ? ` (${x.status})` : ""} in ${ctx.sessionLabel(x.session)}` }),
      describe: (/** @type {any} */ r) => `${r.total} network request(s); ${r.items.filter((/** @type {any} */ x) => x.verdict === "blocked").length} blocked.`,
    }),
    track({
      id: "security", label: "Security interventions", glyph: "⛨", from: "security", defaultOn: true,
      categories: ["security", "network"], fields: ["security.kind", "security.severity", "security.label"], available: needs("security", "blocked"),
      mark: (/** @type {any} */ x, /** @type {any} */ ctx) => ({ kind: x.severity === "blocked" ? "cross" : "triangle", fill: x.severity === "blocked" ? BAD : WARN, r: 7, label: `${x.label} · ${x.kind} (${x.severity}) in ${ctx.sessionLabel(x.session)}${x.cause ? ` · cause: ${x.cause}` : ""}` }),
      describe: (/** @type {any} */ r) => r.total ? `${r.total} intervention(s): ${r.items.slice(0, 3).map((/** @type {any} */ x) => x.label).join("; ")}.` : "No security interventions in range.",
    }),
    track({
      id: "safeOutputs", label: "Safe outputs", glyph: "✉", from: "safeOutputs", defaultOn: false,
      categories: ["safe-output"], fields: ["safeOutputs.type", "safeOutputs.status"], available: needs("safeOutputs"),
      mark: (/** @type {any} */ x) => ({ kind: x.status === "failed" ? "cross" : x.status === "success" ? "square" : "circle", fill: x.status === "failed" ? BAD : x.status === "success" ? OK : FAINT, label: `Safe output ${x.type} · ${x.status || "pending"}` }),
      describe: (/** @type {any} */ r) => `${r.total} safe output request(s): ${r.items.map((/** @type {any} */ x) => `${x.type} ${x.status || "pending"}`).join(", ") || "none"}.`,
    }),
    track({
      id: "errors", label: "Errors & retries", glyph: "↻", from: "retries", defaultOn: false,
      categories: ["reliability", "tool", "mcp"], fields: ["retries.kind", "retries.label"], available: needs("retries"),
      mark: (/** @type {any} */ x, /** @type {any} */ ctx) => ({ kind: x.kind === "retry" ? "triangle" : "cross", fill: x.kind === "retry" ? WARN : BAD, label: `${x.label} (${x.kind}) in ${ctx.sessionLabel(x.session)}` }),
      describe: (/** @type {any} */ r) => `${r.total} error or retry event(s).`,
    }),
    track({
      id: "provenance", label: "Provenance & audit", glyph: "§", from: "events", defaultOn: false,
      categories: ["audit"], fields: ["events.type"], where: () => ({ cat: "audit" }),
      mark: (/** @type {any} */ e, /** @type {any} */ ctx) => ({ kind: "square", fill: FAINT, r: 4, label: `${e.type} in ${ctx.sessionLabel(e.session)}` }),
      describe: (/** @type {any} */ r) => `${r.total} provenance or audit checkpoint(s).`,
    }),
  ];

  // ---------- views ----------
  /** View factory defaults (views render whole panes; tracks render lanes inside the timeline view). */
  const view = (/** @type {any} */ spec) => ({
    kind: "view",
    lifecycle: "stateless: re-rendered from query results; playhead moved by the explorer without re-render",
    missing: "Shows the reason when the recording lacks the telemetry; never fills gaps with estimates.",
    ...spec,
  });
  const on = (/** @type {any} */ ctx) => ctx.state.tracks.filter((/** @type {any} */ t) => t.on).map((/** @type {any} */ t) => ({ t, m: X.getModule(t.id, "track") })).filter((/** @type {any} */ x) => x.m && (!x.m.available || x.m.available(ctx.struct) === true));
  const laneHeight = (/** @type {any} */ t) => Math.round(46 * clamp(t.weight || 1, 0.5, 4) * (t.expanded ? 2.2 : 1));

  const timeline = view({
    id: "timeline", label: "Timeline", glyph: "☰",
    categories: ["*"], fields: ["per track"],
    representations: ["composable lanes on one time axis", "individual marks or hatched density bins per lane"],
    interactions: ["brush to zoom", "click to seek", "ctrl/alt+wheel zoom", "inspect marks", "tracks panel: toggle, reorder, prominence, expand", "arrow keys between lanes and marks"],
    zoom: { run: "lanes aggregate into bins with the top outliers kept", phase: "bins + outliers", turn: "individual turns, calls and tools", event: "individual events" },
    query(/** @type {any} */ ctx) {
      const out = /** @type {any} */ ({});
      for (const { m } of on(ctx)) for (const [k, q] of Object.entries(m.query ? m.query(ctx) || {} : {})) out[`${m.id}|${k}`] = q;
      return out;
    },
    split(/** @type {any} */ data, /** @type {string} */ id) {
      const out = /** @type {any} */ ({});
      for (const [k, v] of Object.entries(data || {})) if (k.startsWith(`${id}|`)) out[k.slice(id.length + 1)] = v;
      return out;
    },
    render(/** @type {HTMLElement} */ el, /** @type {any} */ data, /** @type {any} */ ctx) {
      const lanes = on(ctx);
      if (!lanes.length) { fill(el, note("No tracks are on. Open ", E("b", null, "Tracks"), " to choose what the timeline shows.")); return; }
      const w = ctx.width, x0 = GUTTER, x1 = w - 8, top = 22;
      const natural = lanes.reduce((a, { t }) => a + laneHeight(t), 0), grow = clamp(((ctx.height || 0) - top - 40) / Math.max(1, natural), 1, 2);
      let y = top;
      const body = [];
      for (const { t, m } of lanes) {
        const h = Math.round(laneHeight(t) * grow);
        body.push(m.lane(this.split(data, m.id), ctx, { x0, x1, y, h, expanded: t.expanded }));
        y += h;
      }
      fill(el, [
        svgEl(w, y + 4, `Timeline, ${lanes.length} tracks, ${ctx.zoom.label} zoom`, S("rect", { "data-brush": true, x: x0, y: 0, width: x1 - x0, height: top, fill: "transparent" }), axis(ctx, x0, x1, 0, y), body, playhead(ctx, x0, x1, 0, y)),
        note(S("svg", { width: 14, height: 10, "aria-hidden": "true" }, S("rect", { width: 14, height: 10, class: "agg" })),
          " hatched = aggregated bins (click to zoom in) · solid marks = individual observations · ★ = flagged outlier · ○ dotted = value not recorded · drag across lanes to zoom"),
      ]);
    },
    describe(/** @type {any} */ data, /** @type {any} */ ctx) {
      return `${ctx.zoom.label} zoom over ${fmt.ms(ctx.span)}. ` + on(ctx).map(({ m }) => `${m.label}: ${m.describe(this.split(data, m.id), ctx)}`).join(" ");
    },
  });

  /** Sessions in display order (depth-first), honouring isolation (state.session) and collapsed branches. */
  function visibleSessions(/** @type {any} */ ctx, kinds = ["phase", "agent", "subagent"]) {
    const st = ctx.struct, all = new Map(st.sessions.map((/** @type {any} */ s) => [s.id, s]));
    const collapsed = new Set(ctx.state.collapsed), out = /** @type {any[]} */ ([]);
    const visit = (/** @type {string} */ id, /** @type {number} */ d) => {
      const s = all.get(id);
      if (!s) return;
      const show = kinds.includes(s.kind);
      if (show) out.push({ s, d, hidden: collapsed.has(s.id) ? countDesc(s) : 0 });
      if (collapsed.has(s.id)) return;
      for (const c of [...(s.children || [])].sort((a, b) => (all.get(a)?.start ?? 0) - (all.get(b)?.start ?? 0))) visit(c, show ? d + 1 : d);
    };
    const countDesc = (/** @type {any} */ s) => (s.children || []).reduce((a, /** @type {string} */ c) => a + 1 + countDesc(all.get(c) || {}), 0);
    const roots = ctx.state.session ? [ctx.state.session] : st.sessions.filter((/** @type {any} */ s) => !s.parent || !all.has(s.parent)).map((/** @type {any} */ s) => s.id);
    for (const r of roots) visit(r, 0);
    return out;
  }
  const costText = (/** @type {any} */ c) => (c?.value != null ? `${fmt.aic(c.value)} ${c.kind}` : "cost unavailable");
  const sessionTitle = (/** @type {any} */ s) => `${s.kind} ${s.label}${s.model ? ` · ${s.models?.length > 1 ? s.models.join(", ") : s.model}` : ""} · ${fmt.clock(s.start)}–${s.open ? "open" : fmt.clock(s.end)} (${fmt.ms((s.end ?? s.start) - s.start)}) · ${s.metrics?.calls || 0} calls, ${fmt.tok(s.metrics?.input || 0)} in · own cost ${costText(s.cost?.exclusive)} · incl. children ${costText(s.cost?.inclusive)}`;
  const sessionBtns = (/** @type {any} */ s, /** @type {any} */ ctx) => [
    s.children?.length ? E("button", { type: "button", "data-act": "collapse", "data-id": s.id ?? "", "aria-expanded": String(!ctx.state.collapsed.includes(s.id)), title: "Expand or collapse" }, ctx.state.collapsed.includes(s.id) ? "▸" : "▾") : null,
    E("button", { type: "button", "data-session": s.id ?? "", title: "Isolate this branch" }, "⊙"),
    E("button", { type: "button", "data-act": "compare", "data-id": s.id ?? "", "aria-pressed": String(ctx.state.compare.includes(s.id)), title: "Compare" }, "⇆"),
  ];

  /** Busy intervals in screen space, merging spans closer than `gap` px so mark count is bounded by width, not trace size. */
  function spans(/** @type {number[][]} */ busy, /** @type {(t: number) => number} */ px, gap = 2) {
    /** @type {number[][]} */ const out = [];
    for (const [p, q] of busy || []) {
      const a = px(p), b = px(q), last = out[out.length - 1];
      if (last && a - last[1] <= gap) last[1] = Math.max(last[1], b);
      else out.push([a, b]);
    }
    return out;
  }
  /** Branch row height: rows grow to fill the pane, so a few sessions still use the whole view. */
  const rowHeight = (/** @type {any} */ ctx, /** @type {number} */ n) => clamp(Math.floor(((ctx.height || 0) - 70) / Math.max(1, n)), 34, 96);
  const branches = view({
    id: "branches", label: "Branches", glyph: "⑂",
    categories: ["session", "delegation", "inference"], fields: ["sessions.parent", "sessions.evidence", "sessions.busy", "sessions.cost", "calls.t", "calls.model"],
    representations: ["git-style branch graph", "swimlanes", "hierarchical call tree", "space-time diagram", "flame (icicle) chart"],
    interactions: ["switch layout", "expand/collapse branches", "isolate a branch (⊙)", "compare (⇆)", "inspect sessions and calls", "brush to zoom"],
    zoom: { run: "branch lifetimes + busy periods", phase: "branches + inference dots", turn: "every inference call", event: "every inference call" },
    missing: "Fork edges are drawn only where the recording links a subagent to its spawning tool call; joins only where completion is recorded. Otherwise the child floats without an edge.",
    query: (/** @type {any} */ ctx) => ({ calls: { from: "calls", where: ctx.where("calls"), range: ctx.range, items: { limit: ctx.budget * 2 } } }),
    render(/** @type {HTMLElement} */ el, /** @type {any} */ data, /** @type {any} */ ctx) {
      const layout = ctx.state.layout || "git";
      const pick = X.LAYOUTS.map((/** @type {string} */ l) => E("button", { type: "button", "data-act": "layout", "data-layout": l, "aria-pressed": String(l === layout) }, { git: "Git graph", swimlane: "Swimlanes", tree: "Call tree", spacetime: "Space-time", flame: "Flame" }[l] || l));
      const rows = visibleSessions(ctx);
      const calls = data.calls?.items || [];
      const inner = layout === "tree" ? treeLayout(rows, ctx) : layout === "spacetime" ? spaceTime(rows, calls, ctx) : layout === "flame" ? flame(rows, calls, ctx) : graph(rows, calls, ctx, layout === "swimlane");
      fill(el, [E("div", { class: "uasx-kpis", role: "toolbar", "aria-label": "Branch layout" }, pick,
        ctx.state.session ? [E("button", { type: "button", "data-act": "parent" }, "↑ Parent"), E("button", { type: "button", "data-session": "" }, "Show all")] : null), inner]);
    },
    describe(/** @type {any} */ data, /** @type {any} */ ctx) {
      const rows = visibleSessions(ctx, ["agent", "subagent"]);
      const subs = rows.filter(r => r.s.kind === "subagent");
      const conc = ctx.struct.concurrency?.agents;
      const top = [...subs].sort((a, b) => (b.s.cost?.inclusive?.value || 0) - (a.s.cost?.inclusive?.value || 0))[0];
      return `${rows.length} agent session(s), ${subs.length} subagent(s), max ${conc ?? "unknown"} concurrent agents, ${ctx.struct.capabilities?.find((/** @type {any} */ c) => c.id === "nested")?.supported ? "nested delegation recorded" : "no nested delegation"}.${top ? ` Costliest subagent: ${top.s.label} (${costText(top.s.cost?.inclusive)} incl. children).` : ""}`;
    },
  });

  /** Git graph and swimlanes: one row per session; HTML labels (buttons) beside one SVG. */
  function graph(/** @type {any[]} */ rows, /** @type {any[]} */ calls, /** @type {any} */ ctx, /** @type {boolean} */ swim) {
    const ROW = rowHeight(ctx, rows.length);
    const LW = Math.round(clamp(ctx.width * 0.26, 230, 360)), w = Math.max(200, ctx.width - LW), x0 = 10, x1 = w - 10, h = rows.length * ROW + 24;
    const x = scale(ctx.range, [x0, x1]), cx = (/** @type {number} */ t) => clamp(x(t), x0 - 6, x1 + 6);
    const rowOf = new Map(rows.map((r, i) => [r.s.id, i])), yOf = (/** @type {number} */ i) => 24 + i * ROW + ROW / 2;
    const edges = [], lines = [], dots = [];
    rows.forEach(({ s, hidden }, i) => {
      const y = yOf(i), col = s.model ? ctx.modelColor(s.model) : "currentColor", a = cx(s.start), b = cx(s.end ?? ctx.range[1]);
      const label = sessionTitle(s);
      if (swim) lines.push(S("rect", { x: x0, y: y - ROW / 2 + 2, width: x1 - x0, height: ROW - 4, fill: "currentColor", opacity: i % 2 ? 0.03 : 0.06 }));
      const bar = [S("line", { x1: r1(a), x2: r1(Math.max(a + 2, b)), y1: y, y2: y, stroke: col, "stroke-width": swim ? 4 : 3, "stroke-dasharray": s.open ? "6 4" : null, opacity: s.kind === "phase" ? 0.45 : 0.9 }),
        spans(s.busy, cx).map(([p, q]) => S("rect", { x: r1(p), y: y - (swim ? 9 : 5), width: r1(Math.max(1.5, q - p)), height: swim ? 18 : 10, rx: 2, fill: col, opacity: ".55" })),
        S("circle", { cx: r1(a), cy: y, r: 5, fill: col, stroke: "rgba(0,0,0,.5)" }),
        s.open ? null : S("rect", { x: r1(b - 4), y: y - 4, width: 8, height: 8, fill: col, stroke: "rgba(0,0,0,.5)" }),
        hidden ? S("text", { class: "dim", x: r1(b + 8), y: y + 4 }, `+${hidden} hidden`) : null];
      lines.push(item(ref("session", s.id), label, bar));
      const ev = s.evidence || {}, pi = rowOf.get(s.parent);
      if (pi != null && ev.forkT != null) {
        const fx = cx(ev.forkT), py = yOf(pi);
        edges.push(S("path", { d: `M${r1(fx)},${py} C${r1(fx)},${r1((py + y) / 2)} ${r1(a)},${r1((py + y) / 2)} ${r1(a)},${y}`, fill: "none", stroke: col, "stroke-width": 2, opacity: ".8" },
          S("title", null, `Fork: ${ctx.sessionLabel(s.parent)} delegated to ${s.label} at ${fmt.clock(ev.forkT)} (recorded via ${ev.via || "tool call"})`)));
        if (ev.joinT != null) {
          const jx = cx(ev.joinT);
          edges.push(S("path", { d: `M${r1(b)},${y} C${r1(b)},${r1((py + y) / 2)} ${r1(jx)},${r1((py + y) / 2)} ${r1(jx)},${py}`, fill: "none", stroke: col, "stroke-width": 2, "stroke-dasharray": "4 3", opacity: ".8" },
            S("title", null, `Join: ${ctx.sessionLabel(s.parent)} received ${s.label}'s result at ${fmt.clock(ev.joinT)} (recorded)`)));
        }
      }
    });
    for (const c of calls) {
      const i = rowOf.get(c.session);
      if (i == null) continue;
      dots.push(item(ref("call", c.index), callLabel(c, ctx), glyphAt(c.flag ? "star" : ctx.modelShape(c.model), x(c.t), yOf(i), c.flag ? 7 : 4, ctx.modelColor(c.model))));
    }
    const labels = rows.map(({ s, d }) => E("li", { role: "treeitem", tabindex: "-1", "data-ref": ref("session", s.id), "aria-level": d + 1, title: sessionTitle(s), style: `height:${ROW}px;padding-left:${d * 12}px;overflow:hidden;text-overflow:ellipsis` },
      sessionBtns(s, ctx), " ", E("span", null, `${s.kind === "subagent" ? "⑂" : s.kind === "agent" ? "●" : "◦"} ${s.label}`), " ", E("span", { class: "dim mono" }, s.model ? s.model : "")));
    return [
      E("div", { class: "uasx-branch", style: `display:grid;grid-template-columns:${LW}px 1fr;align-items:start` },
        E("ol", { role: "tree", "aria-label": "Sessions", style: "list-style:none;margin:24px 0 0;padding:0;white-space:nowrap;overflow:hidden" }, labels),
        svgEl(w, h, swim ? "Swimlanes" : "Git-style branch graph", S("rect", { "data-brush": true, x: x0, y: 0, width: x1 - x0, height: h, fill: "transparent" }), axis(ctx, x0, x1, 0, h),
          S("g", { "data-lane": "branches", tabindex: "0", "aria-label": "Branches and inference calls" }, lines, edges, dots), playhead(ctx, x0, x1, 0, h))),
      note("● start · ■ recorded end · dashed line = still open · solid curve = recorded fork · dashed curve = recorded result join · dots = inference calls (shape and colour by model, ★ flagged)"),
    ];
  }

  /** Hierarchical call tree: inclusive and exclusive metrics side by side (no double counting). */
  function treeLayout(/** @type {any[]} */ rows, /** @type {any} */ ctx) {
    const tr = rows.map(({ s, d, hidden }) => {
      const m = s.metrics || {}, inc = s.inclusive || m;
      return E("tr", { role: "treeitem", tabindex: "-1", "aria-level": d + 1, "data-ref": ref("session", s.id) },
        E("th", { scope: "row", style: `padding-left:${d * 16 + 4}px` }, sessionBtns(s, ctx), ` ${s.kind === "subagent" ? "⑂" : s.kind === "agent" ? "●" : "◦"} ${s.label}`, hidden ? [" ", E("span", { class: "dim" }, `+${hidden}`)] : null),
        E("td", { class: "mono" }, (s.models || [s.model]).filter(Boolean).join(", ") || "—"),
        E("td", { class: "n" }, fmt.ms((s.end ?? s.start) - s.start)),
        E("td", { class: "n" }, `${m.calls || 0} / ${inc.calls || 0}`),
        E("td", { class: "n" }, `${fmt.tok(m.input || 0)} / ${fmt.tok(inc.input || 0)}`),
        E("td", { class: "n" }, `${s.cost?.exclusive?.value != null ? fmt.aic(s.cost.exclusive.value) : "—"} / ${s.cost?.inclusive?.value != null ? fmt.aic(s.cost.inclusive.value) : "—"} `, prov(s.cost?.inclusive?.kind || "unavailable", s.cost?.inclusive?.source)),
        E("td", { class: "n" }, `${m.tools || 0}`),
        E("td", { class: "n" }, m.peakContext ? fmt.tok(m.peakContext) : "—"));
    });
    return [
      E("table", { class: "uasx-table", role: "treegrid", "aria-label": "Session call tree" }, thead("Session", "Models", "Duration", "Calls own / incl.", "Input own / incl.", "Cost own / incl.", "Tools", "Peak context"), E("tbody", null, tr)),
      note(`"own" is the session's exclusive figure; "incl." adds its descendants once. Totals are never summed across rows.`),
    ];
  }

  /** Space-time diagram: time flows down, one column per session, diagonal messages at recorded forks and joins. */
  function spaceTime(/** @type {any[]} */ rows, /** @type {any[]} */ calls, /** @type {any} */ ctx) {
    const cols = rows.filter(r => r.s.kind !== "phase"), CW = clamp(Math.floor((ctx.width - 60) / Math.max(1, cols.length)), 60, 180);
    const w = 60 + cols.length * CW, h = clamp(ctx.height - 60, 320, 900), y0 = 40, y1 = h - 10;
    const y = scale(ctx.range, [y0, y1]), cy = (/** @type {number} */ t) => clamp(y(t), y0 - 4, y1 + 4), colOf = new Map(cols.map((r, i) => [r.s.id, 60 + i * CW + CW / 2]));
    const out = [];
    for (const { s } of cols) {
      const cx = colOf.get(s.id), col = s.model ? ctx.modelColor(s.model) : "currentColor";
      out.push(S("text", { x: cx, y: 16, "text-anchor": "middle" }, s.label.slice(0, 16)), S("text", { class: "dim mono", x: cx, y: 30, "text-anchor": "middle" }, (s.model || "").slice(0, 18)));
      out.push(item(ref("session", s.id), sessionTitle(s), [S("line", { x1: cx, x2: cx, y1: r1(cy(s.start)), y2: r1(cy(s.end ?? ctx.range[1])), stroke: col, "stroke-width": 3, "stroke-dasharray": s.open ? "6 4" : null }),
        spans(s.busy, cy).map(([p, q]) => S("rect", { x: cx - 6, y: r1(p), width: 12, height: r1(Math.max(1.5, q - p)), fill: col, opacity: ".5" }))]));
      const pc = colOf.get(s.parent), ev = s.evidence || {};
      if (pc != null && ev.forkT != null) out.push(S("line", { x1: pc, y1: r1(cy(ev.forkT)), x2: cx, y2: r1(cy(s.start)), stroke: col, "stroke-width": 1.5, "marker-end": "url(#uasx-arrow)" }, S("title", null, `Fork to ${s.label} at ${fmt.clock(ev.forkT)} (recorded)`)));
      if (pc != null && ev.joinT != null) out.push(S("line", { x1: cx, y1: r1(cy(s.end ?? ev.joinT)), x2: pc, y2: r1(cy(ev.joinT)), stroke: col, "stroke-width": 1.5, "stroke-dasharray": "4 3", "marker-end": "url(#uasx-arrow)" }, S("title", null, `Result of ${s.label} integrated at ${fmt.clock(ev.joinT)} (recorded)`)));
    }
    for (const c of calls) { const cx = colOf.get(c.session); if (cx != null) out.push(item(ref("call", c.index), callLabel(c, ctx), glyphAt(c.flag ? "star" : ctx.modelShape(c.model), cx, y(c.t), c.flag ? 7 : 4, ctx.modelColor(c.model)))); }
    return svgEl(w, h, "Space-time diagram: time flows downward", ARROW, S("g", { "data-lane": "spacetime", tabindex: "0", "aria-label": "Sessions over time" }, out), playhead(ctx, 50, w, y0, y1, "y"));
  }

  /** Flame (icicle) chart: x = time, y = delegation depth; inference calls nested under their session. */
  function flame(/** @type {any[]} */ rows, /** @type {any[]} */ calls, /** @type {any} */ ctx) {
    const maxD = Math.max(0, ...rows.map(r => r.d)), RH = clamp(Math.floor(((ctx.height || 0) - 70) / (maxD + 2)) - 2, 26, 64);
    const w = ctx.width, x0 = 8, x1 = w - 8, x = scale(ctx.range, [x0, x1]), cx = (/** @type {number} */ t) => clamp(x(t), x0, x1);
    const depthOf = new Map(rows.map(r => [r.s.id, r.d]));
    const h = (maxD + 2) * (RH + 2) + 24;
    const out = [];
    for (const { s, d } of rows) {
      const a = cx(s.start), b = cx(s.end ?? ctx.range[1]), wd = Math.max(2, b - a), y = 24 + d * (RH + 2);
      out.push(item(ref("session", s.id), sessionTitle(s), [S("rect", { x: r1(a), y, width: r1(wd), height: RH, fill: s.model ? ctx.modelColor(s.model) : "currentColor", "fill-opacity": s.kind === "phase" ? 0.18 : 0.55, stroke: "rgba(0,0,0,.4)" }),
        wd > 60 ? S("text", { x: r1(a + 4), y: y + 17 }, s.label.slice(0, Math.floor(wd / 9))) : null]));
    }
    for (const c of calls) {
      const d = depthOf.get(c.session);
      if (d == null) continue;
      const a = cx(c.t0 ?? c.t), b = cx(c.t), y = 24 + (d + 1) * (RH + 2);
      out.push(item(ref("call", c.index), callLabel(c, ctx), S("rect", { x: r1(a), y: y + 6, width: r1(Math.max(2, b - a)), height: RH - 12, fill: ctx.modelColor(c.model), stroke: c.flag ? "var(--uas-bad)" : "rgba(0,0,0,.4)", "stroke-width": c.flag ? 2 : 0.5 })));
    }
    return [
      svgEl(w, h, "Flame chart of sessions and inference calls", S("rect", { "data-brush": true, x: x0, y: 0, width: x1 - x0, height: h, fill: "transparent" }), axis(ctx, x0, x1, 0, h), S("g", { "data-lane": "flame", tabindex: "0", "aria-label": "Flame chart" }, out), playhead(ctx, x0, x1, 0, h)),
      note("Each row is one delegation level; thin bars under a session are its inference calls (latency = width)."),
    ];
  }

  /** Horizontal proportional bar list: [{ key, value, label, fill, ref?, act? }]; values share one unit; act is an attribute object. */
  function barList(/** @type {any[]} */ rows, /** @type {number} */ w, /** @type {(v: number) => string} */ unit, /** @type {string} */ label) {
    const max = Math.max(1e-9, ...rows.map(r => r.value || 0)), LW = Math.min(240, w * 0.38), BH = 20;
    const h = rows.length * (BH + 4) + 4;
    const body = rows.map((r, i) => {
      const y = 2 + i * (BH + 4), bw = r.value == null ? 0 : Math.max(2, ((r.value || 0) / max) * (w - LW - 90));
      const inner = [S("rect", { x: LW, y, width: r1(bw), height: BH, rx: 2, fill: r.fill || "var(--uas-sel)", stroke: "rgba(0,0,0,.4)" }),
        r.value == null ? missingAt(LW + 6, y + BH / 2, 5) : null,
        S("text", { x: LW - 6, y: y + 14, "text-anchor": "end" }, String(r.key).slice(0, 34)),
        S("text", { class: "mono", x: r1(LW + bw + 6), y: y + 14 }, `${r.value == null ? "not recorded" : unit(r.value)}${r.extra ? ` ${r.extra}` : ""}`)];
      return r.ref ? item(r.ref, r.label || `${r.key}: ${r.value == null ? "not recorded" : unit(r.value)}`, inner) : item("", r.label || r.key, inner, r.act);
    });
    return svgEl(w, h, label, S("g", { "data-lane": label, tabindex: "0", "aria-label": label }, body));
  }
  /** Stacked proportional bar (one unit): parts [{ label, value, fill, cls? }]. Missing parts are listed, not drawn. */
  function stack(/** @type {any[]} */ parts, /** @type {number} */ w, /** @type {(v: number) => string} */ unit, h = 26) {
    const known = parts.filter(p => n(p.value) != null && p.value > 0), total = sum(known, p => p.value) || 1;
    let x = 0;
    const segs = known.map(p => {
      const pw = (p.value / total) * w;
      const seg = [S("rect", { x: r1(x), y: 0, width: r1(pw), height: h, fill: p.fill, class: p.cls || "", stroke: "rgba(0,0,0,.45)" }, S("title", null, `${p.label}: ${unit(p.value)} (${fmt.pct(p.value / total)})`)),
        pw > 70 ? S("text", { x: r1(x + 4), y: h / 2 + 5 }, p.label) : null];
      x += pw;
      return seg;
    });
    const absent = parts.filter(p => n(p.value) == null).map(p => p.label);
    return [S("svg", { viewBox: `0 0 ${w} ${h}`, width: w, height: h, role: "img", "aria-label": known.map(p => `${p.label} ${unit(p.value)}`).join(", ") }, segs),
      absent.length ? note(`Not recorded: ${absent.join(", ")}.`) : null];
  }
  const kpi = (/** @type {string} */ label, /** @type {string} */ value, /** @type {string} */ p = "", title = "") => E("div", { title: title ?? "" }, E("b", null, value), label, p ? prov(p, title) : null);
  /** A 14 px model glyph for legends and headings. */
  const swatch = (/** @type {string} */ kind, /** @type {string} */ color) => S("svg", { width: 14, height: 14, viewBox: "-7 -7 14 14", "aria-hidden": "true" }, glyphAt(kind, 0, 0, 5, color));
  const legend = (/** @type {any} */ ctx) => E("div", { class: "uasx-kpis", "aria-label": "Model legend" }, (ctx.struct.models || []).map((/** @type {any} */ m) => E("div", null, swatch(ctx.modelShape(m.id), ctx.modelColor(m.id)), " ", E("span", { class: "mono" }, m.id))));
  const tokenParts = (/** @type {any} */ t, /** @type {any} */ ctx) => [
    { label: "uncached input", value: t.input != null && t.cacheRead != null ? t.input - t.cacheRead : t.input, fill: PALETTE[0] },
    { label: "cached input", value: t.cacheRead, fill: PALETTE[0], cls: "agg" },
    { label: "output", value: t.output, fill: PALETTE[1] },
    { label: "reasoning", value: t.reasoning, fill: PALETTE[3] },
  ];

  const models = view({
    id: "models", label: "Models", glyph: "◆",
    categories: ["inference", "routing"], fields: ["calls.model", "calls.tokens", "calls.latencyMs", "calls.cost", "routing.*", "transitions.*"],
    representations: ["per-model token stacks", "session × model small multiples", "routing and transition log", "latency vs prompt-size scatter"],
    interactions: ["filter by model", "inspect calls and routing events", "jump to session"],
    zoom: { run: "per-model totals", phase: "per-model totals in range", turn: "individual calls in the scatter", event: "individual calls" },
    available: needs("models", "inference"),
    query: (/** @type {any} */ ctx) => {
      const M = { calls: ["count"], input: ["sum", "tokens.input"], output: ["sum", "tokens.output"], cacheRead: ["sum", "tokens.cacheRead"], reasoning: ["sum", "tokens.reasoning"], cost: ["sum", "cost.value"], latency: ["avg", "latencyMs"] };
      return {
        byModel: { from: "calls", where: ctx.where("calls"), range: ctx.range, groupBy: "model", measures: M, items: false },
        matrix: { from: "calls", where: ctx.where("calls"), range: ctx.range, groupBy: ["session", "model"], groupLimit: 60, measures: { cost: ["sum", "cost.value"], input: ["sum", "tokens.input"] }, items: false },
        calls: { from: "calls", where: ctx.where("calls"), range: ctx.range, items: { limit: ctx.budget } },
        routing: { from: "routing", where: ctx.where("routing"), range: ctx.range, items: { limit: 40 } },
        transitions: { from: "transitions", where: ctx.where("transitions"), range: ctx.range, items: { limit: 40 } },
      };
    },
    render(/** @type {HTMLElement} */ el, /** @type {any} */ data, /** @type {any} */ ctx) {
      const w = Math.min(ctx.width, 1400), groups = data.byModel?.groups || [];
      const cards = groups.map((/** @type {any} */ g) => {
        const m = g.measures, t = { input: m.input.value, output: m.output.value, cacheRead: m.cacheRead.n ? m.cacheRead.value : null, reasoning: m.reasoning.n ? m.reasoning.value : null };
        return E("section", { style: "margin:4px 0 10px" },
          E("h4", { style: "margin:0 0 3px" },
            E("button", { type: "button", "data-act": "filter", "data-key": "model", "data-value": ctx.state.filter.model === g.key ? "" : g.key ?? "", "aria-pressed": String(ctx.state.filter.model === g.key), title: "Filter every view to this model" },
              swatch(ctx.modelShape(g.key), ctx.modelColor(g.key)), ` ${g.key ?? ""}`),
            "\n ",
            E("span", { class: "mono" }, `${g.count} calls · ${m.cost.n ? fmt.aic(m.cost.value) : "cost not recorded"}${m.cost.missing ? ` (+${m.cost.missing} unpriced)` : ""} · avg ${m.latency.value != null ? fmt.ms(m.latency.value) : "latency n/a"}`)),
          stack(tokenParts(t, ctx), w - 20, fmt.tok, 22));
      });
      // small multiples: rows = sessions, columns = models; cell area ∝ input tokens, label = cost
      const ms = groups.map((/** @type {any} */ g) => g.key), cells = data.matrix?.groups || [];
      const sess = [...new Set(cells.map((/** @type {any} */ c) => c.parts?.[0]))];
      const maxIn = Math.max(1, ...cells.map((/** @type {any} */ c) => c.measures.input.value || 0)), CW = 120, RH = 34, LW = 180;
      const grid = svgEl(LW + ms.length * CW, 24 + sess.length * RH, "Sessions by model: square area is input tokens",
        ms.map((/** @type {string} */ m, /** @type {number} */ j) => S("text", { class: "mono", x: LW + j * CW + CW / 2, y: 14, "text-anchor": "middle" }, m.slice(0, 16))),
        sess.map((s, i) => S("g", null, S("text", { x: LW - 6, y: 24 + i * RH + RH / 2 + 4, "text-anchor": "end", "data-session": s ?? "" }, ctx.sessionLabel(s).slice(0, 22)), ms.map((/** @type {string} */ m, /** @type {number} */ j) => {
          const c = cells.find((/** @type {any} */ q) => q.parts?.[0] === s && q.parts?.[1] === m);
          if (!c) return null;
          const side = Math.max(4, Math.sqrt((c.measures.input.value || 0) / maxIn) * (RH - 6)), cx = LW + j * CW + CW / 2 - 24, cy = 24 + i * RH + RH / 2;
          return S("g", { "data-session": s ?? "" },
            S("rect", { x: r1(cx - side / 2), y: r1(cy - side / 2), width: r1(side), height: r1(side), fill: ctx.modelColor(m), stroke: "rgba(0,0,0,.5)" }),
            S("text", { class: "mono", x: cx + RH / 2, y: cy + 4 }, c.measures.cost.n ? fmt.aic(c.measures.cost.value) : `${c.count}×`),
            S("title", null, `${ctx.sessionLabel(s)} on ${m}: ${c.count} calls, ${fmt.tok(c.measures.input.value)} input, ${c.measures.cost.n ? fmt.aic(c.measures.cost.value) : "cost not recorded"}`));
        }))));
      // scatter: prompt tokens (x) vs latency (y), one mark per call
      const calls = data.calls?.items || [], SW = Math.min(w - 20, 1100), SH = clamp(Math.round(ctx.height * 0.5), 220, 520), P = 44;
      const xs = scale([0, Math.max(1, ...calls.map((/** @type {any} */ c) => c.tokens?.input || 0))], [P, SW - 10]), ys = scale([0, Math.max(1, ...calls.map((/** @type {any} */ c) => c.latencyMs || 0))], [SH - 22, 8]);
      const scatter = svgEl(SW, SH, "Inference calls: prompt tokens versus latency",
        S("line", { x1: P, x2: SW, y1: SH - 22, y2: SH - 22, stroke: "currentColor", opacity: ".3" }),
        S("line", { x1: P, x2: P, y1: 0, y2: SH - 22, stroke: "currentColor", opacity: ".3" }),
        S("text", { class: "dim", x: SW - 10, y: SH - 6, "text-anchor": "end" }, "prompt tokens →"),
        S("text", { class: "dim", x: 4, y: 12 }, "latency ↑"),
        S("g", { "data-lane": "scatter", tabindex: "0", "aria-label": "Calls by prompt size and latency" },
          calls.filter((/** @type {any} */ c) => c.tokens?.input != null && c.latencyMs != null).map((/** @type {any} */ c) => item(ref("call", c.index), callLabel(c, ctx), glyphAt(c.flag ? "star" : ctx.modelShape(c.model), xs(c.tokens.input), ys(c.latencyMs), c.flag ? 8 : 5, ctx.modelColor(c.model))))));
      const log = [...(data.routing?.items || []).map((/** @type {any} */ r) => ({ t: r.t, body: [`${r.fallback ? "△ fallback" : r.kind === "policy" ? "■ policy" : "◇ route"} `, E("span", { class: "mono" }, `${r.from || "—"} → ${r.to || "—"}`), ` ${r.source || ""}`], r: itemRef("routing", r), s: r.session })),
        ...(data.transitions?.items || []).map((/** @type {any} */ x) => ({ t: x.t, body: [`${x.explained ? "⇄ switch" : "⚠ unexplained switch"} `, E("span", { class: "mono" }, `${x.from ?? ""} → ${x.to ?? ""}`), x.explained ? "" : " (no routing decision recorded)"], r: itemRef("transitions", x), s: x.session }))].sort((a, b) => a.t - b.t);
      fill(el, [legend(ctx), cards.length ? cards : note("No inference calls in range."), E("h4", null, "Who used which model"), grid, E("h4", null, "Latency vs prompt size"), scatter, E("h4", null, "Routing decisions and model transitions"),
        log.length ? E("ol", { class: "mono", style: "font-size:14px;padding-left:22px" }, log.map(l => listButton(l.r, `${fmt.clock(l.t)} · ${ctx.sessionLabel(l.s)} · `, l.body)))
          : note("No routing decisions or model transitions recorded in range.")]);
    },
    describe(/** @type {any} */ data, /** @type {any} */ ctx) {
      const g = data.byModel?.groups || [], tr = data.transitions?.items || [];
      return `${g.length} model(s): ${g.map((/** @type {any} */ x) => `${x.key} ${x.count} calls${x.measures.cost.n ? `, ${fmt.aic(x.measures.cost.value)}` : ""}`).join("; ")}. ${tr.filter((/** @type {any} */ x) => !x.explained).length} unexplained model transition(s).`;
    },
  });

  const DASH = ["", "6 3", "2 3", "8 3 2 3", "1 2"];
  const context = view({
    id: "context", label: "Context", glyph: "▤",
    categories: ["context", "inference"], fields: ["context.tokens", "context.window", "compactions.*", "resets.*", "footprint.*", "definitions.*"],
    representations: ["context growth lines per session (measured prompt tokens)", "window capacity lines", "compaction and reset markers", "memory map of recorded input sizes (characters)", "pressure comparison bars"],
    interactions: ["inspect a call's context", "compare sessions (⇆)", "isolate a session", "brush to zoom"],
    zoom: { run: "one line per session", phase: "lines + compaction markers", turn: "a point per inference call", event: "a point per inference call" },
    missing: "Composition is shown only as recorded sizes in characters; it is never converted to tokens or apportioned across the window.",
    available: needs("context"),
    // Compared sessions (⇆) replace the selected-session scope for the lines, so a parent can sit beside its child.
    query: (/** @type {any} */ ctx, cmp = ctx.state.compare.length ? { session: undefined } : {}) => ({
      points: { from: "context", where: ctx.where("context", cmp), range: ctx.range, items: { limit: 600 } },
      compactions: { from: "compactions", where: ctx.where("compactions", cmp), range: ctx.range, items: { limit: 50 } },
      resets: { from: "resets", where: ctx.where("resets", cmp), range: ctx.range, items: { limit: 50 } },
      footprint: { from: "footprint", where: ctx.where("footprint"), groupBy: ["session", "part"], measures: { chars: ["sum", "chars"] }, items: false },
      definitions: { from: "definitions", where: ctx.where("definitions"), items: { limit: 20 } },
    }),
    render(/** @type {HTMLElement} */ el, /** @type {any} */ data, /** @type {any} */ ctx) {
      const pts = data.points?.items || [], w = ctx.width, h = clamp(Math.round(ctx.height - 110), 240, 1000), x0 = 72, x1 = w - 10, y0 = 10, y1 = h - 22;
      const bySess = new Map();
      for (const p of pts) (bySess.get(p.session) || bySess.set(p.session, []).get(p.session)).push(p);
      const compare = ctx.state.compare.length ? new Set(ctx.state.compare) : null;
      const ids = [...bySess.keys()].filter(id => !compare || compare.has(id));
      const ymax = Math.max(1, ...ids.flatMap(id => bySess.get(id).map((/** @type {any} */ p) => Math.max(p.tokens, p.window || 0))));
      const x = scale(ctx.range, [x0, x1]), y = scale([0, ymax], [y1, y0]);
      const body = [];
      for (let k = 1; k <= 4; k++) { const v = (ymax * k) / 4; body.push(S("line", { x1: x0, x2: x1, y1: r1(y(v)), y2: r1(y(v)), stroke: "currentColor", opacity: ".08" }), S("text", { class: "dim mono", x: x0 - 4, y: r1(y(v) + 4), "text-anchor": "end" }, fmt.tok(v))); }
      ids.forEach((id, k) => {
        const ps = bySess.get(id).sort((/** @type {any} */ a, /** @type {any} */ b) => a.t - b.t), s = ctx.sessions.get(id), col = ctx.modelColor(s?.model || ps[0]?.model), dash = DASH[k % DASH.length];
        const win = ps.find((/** @type {any} */ p) => p.window)?.window;
        if (win) body.push(S("line", { x1: x0, x2: x1, y1: r1(y(win)), y2: r1(y(win)), stroke: col, "stroke-dasharray": "2 4", opacity: ".8" }, S("title", null, `${ctx.sessionLabel(id)} window: ${fmt.tok(win)} tokens (${ps[0].windowSource || "source unknown"})`)),
          S("text", { class: "mono", x: x1 - 4, y: r1(y(win) - 4), "text-anchor": "end" }, `${ctx.sessionLabel(id)} window ${fmt.tok(win)}`));
        body.push(S("path", { d: ps.map((/** @type {any} */ p, /** @type {number} */ i) => `${i ? "L" : "M"}${r1(x(p.t))},${r1(y(p.tokens))}`).join(""), fill: "none", stroke: col, "stroke-width": 2.5, "stroke-dasharray": dash }, S("title", null, ctx.sessionLabel(id))));
        body.push(ps.map((/** @type {any} */ p) => item(itemRef("context", p), `${ctx.sessionLabel(id)} call #${p.call}: ${fmt.tok(p.tokens)} prompt tokens${p.window ? ` of ${fmt.tok(p.window)} (${fmt.pct(p.tokens / p.window)})` : ", window unavailable"} · ${p.cacheRead != null ? `${fmt.tok(p.cacheRead)} cached` : "cache n/a"}`, glyphAt(k % 2 ? "square" : "circle", x(p.t), y(p.tokens), 4, col))));
      });
      const shown = (/** @type {any} */ m) => !compare || compare.has(m.session);
      for (const c of (data.compactions?.items || []).filter(shown)) body.push(item(c.i0 != null ? ref("event", c.i0) : "", `Compaction (${c.trigger || "trigger unknown"}, ${c.strategy || ""}) in ${ctx.sessionLabel(c.session)}: ${c.pre != null ? fmt.tok(c.pre) : "?"} → ${c.post != null ? fmt.tok(c.post) : "?"} tokens`,
        [S("line", { x1: r1(x(c.t)), x2: r1(x(c.t)), y1: c.pre != null ? r1(y(c.pre)) : y0, y2: c.post != null ? r1(y(c.post)) : y1, stroke: "var(--uas-warn)", "stroke-width": 3, "marker-end": "url(#uasx-arrow)" }), S("text", { x: r1(x(c.t) + 5), y: y0 + 14 }, "⇣ compaction")]));
      for (const r of (data.resets?.items || []).filter(shown)) body.push(item(itemRef("resets", r), `Context reset in ${ctx.sessionLabel(r.session)}: new conversation (${r.evidence})`,
        [S("line", { x1: r1(x(r.t)), x2: r1(x(r.t)), y1: y0, y2: y1, stroke: "var(--uas-bad)", "stroke-width": 2, "stroke-dasharray": "5 3" }), S("text", { x: r1(x(r.t) + 5), y: y0 + 30 }, "↺ reset")]));
      const chart = svgEl(w, h, "Context growth per session in measured prompt tokens", ARROW, S("rect", { "data-brush": true, x: x0, y: 0, width: x1 - x0, height: h, fill: "transparent" }), axis(ctx, x0, x1, y1, 22),
        S("g", { "data-lane": "context", tabindex: "0", "aria-label": "Context points" }, body), playhead(ctx, x0, x1, y0, y1));
      // pressure comparison: peak utilization per session (measured tokens ÷ known window)
      const peaks = ids.map(id => { const ps = bySess.get(id), b = biggest(ps, p => p.tokens); return { key: ctx.sessionLabel(id), value: b?.window ? b.tokens / b.window : null, fill: ctx.modelColor(ctx.sessions.get(id)?.model), ref: itemRef("context", b), label: `${ctx.sessionLabel(id)} peak ${fmt.tok(b?.tokens)}${b?.window ? ` = ${fmt.pct(b.tokens / b.window)} of window` : " (window unavailable)"}` }; }).sort((a, b) => (b.value || 0) - (a.value || 0));
      // memory map: recorded input sizes per part (characters, not tokens)
      const fp = (data.footprint?.groups || []).filter((/** @type {any} */ g) => !ctx.state.session || descOf(ctx, ctx.state.session).has(g.parts?.[0]));
      const parts = new Map();
      for (const g of fp) parts.set(g.parts?.[1], (parts.get(g.parts?.[1]) || 0) + (g.measures.chars.value || 0));
      const MW = Math.min(w - 20, 900), MH = 150, tiles = treemap([...parts].map(([k, v], i) => ({ key: k, value: v, fill: PALETTE[i % PALETTE.length] })), 0, 0, MW, MH);
      const map = tiles.length ? svgEl(MW, MH, "Memory map of recorded input sizes in characters", tiles.map((/** @type {any} */ t) => S("g", null,
        S("rect", { x: r1(t.x), y: r1(t.y), width: r1(t.w), height: r1(t.h), fill: t.fill, "fill-opacity": ".6", stroke: "rgba(0,0,0,.5)" }),
        t.w > 80 && t.h > 30 ? [S("text", { x: r1(t.x + 4), y: r1(t.y + 16) }, t.key ?? ""), S("text", { class: "mono", x: r1(t.x + 4), y: r1(t.y + 31) }, fmt.chars(t.value))] : null,
        S("title", null, `${t.key}: ${fmt.chars(t.value)} (recorded characters)`)))) : note("No recorded input sizes.");
      const defs = (data.definitions?.items || []).map((/** @type {any} */ d) => `${d.tools} tool definitions${d.deferred ? ` (${d.deferred} deferred)` : ""} on ${d.surface ?? ""}${d.size != null ? `, ${fmt.chars(d.size)}` : " — definition size not recorded"}`).join("; ");
      fill(el, [chart, note(`Lines are measured prompt tokens per inference call (one line per session; line style distinguishes sessions). Dotted horizontal lines are model windows.${compare ? " Comparing selected sessions." : " Use ⇆ in Branches to compare a parent with its children."}`),
        E("h4", null, "Context pressure (peak ÷ window)"), peaks.length ? barList(peaks, Math.min(w - 20, 900), fmt.pct, "Context pressure by session") : note("No context measurements in range."),
        E("h4", null, "What fills the context ", prov("derived", "Sums of recorded character counts measured before redaction")), map,
        note(`Sizes are characters measured before redaction, not tokens; precise token composition is not recorded.${defs ? ` ${defs}.` : ""}`)]);
    },
    describe(/** @type {any} */ data, /** @type {any} */ ctx) {
      const pts = data.points?.items || [], b = biggest(pts, p => (p.window ? p.tokens / p.window : 0));
      return `${pts.length} context measurement(s). ${b?.window ? `Highest pressure: ${ctx.sessionLabel(b.session)} at ${fmt.pct(b.tokens / b.window)} of its window (${fmt.clock(b.t)}).` : ""} ${(data.compactions?.items || []).length} compaction(s), ${(data.resets?.items || []).length} reset(s).`;
    },
  });
  function descOf(/** @type {any} */ ctx, /** @type {string} */ id) {
    const out = new Set(), walk = (/** @type {string} */ s) => { if (out.has(s)) return; out.add(s); for (const c of ctx.sessions.get(s)?.children || []) walk(c); };
    walk(id);
    return out;
  }

  /** Treemap SVG of [{ key, value, fill, act?, label }] (act: attribute object); tiles larger than the median are labelled. */
  function tiles(/** @type {any[]} */ rows, /** @type {number} */ w, /** @type {number} */ h, /** @type {(v: number) => string} */ unit, /** @type {string} */ label) {
    const ts = treemap(rows, 0, 0, w, h);
    if (!ts.length) return null;
    return svgEl(w, h, label, S("g", { "data-lane": label, tabindex: "0", "aria-label": label }, ts.map((/** @type {any} */ t) => {
      const inner = [S("rect", { x: r1(t.x), y: r1(t.y), width: r1(Math.max(0, t.w - 1)), height: r1(Math.max(0, t.h - 1)), fill: t.fill, "fill-opacity": t.dim ? 0.3 : 0.7, stroke: "rgba(0,0,0,.55)" }),
        t.w > 90 && t.h > 34 ? [S("text", { x: r1(t.x + 5), y: r1(t.y + 17) }, String(t.key).slice(0, Math.floor(t.w / 9))), S("text", { class: "mono", x: r1(t.x + 5), y: r1(t.y + 33) }, unit(t.value))] : null];
      const title = t.label || `${t.key}: ${unit(t.value)}`;
      return t.ref ? item(t.ref, title, inner) : item("", title, inner, { ...t.act, tabindex: "-1", role: "button", "aria-label": title });
    })));
  }

  const mcp = view({
    id: "mcp", label: "MCP", glyph: "⚙",
    categories: ["tool", "mcp", "security"], fields: ["tools.args", "tools.result", "tools.durationMs", "tools.ok", "rpc.*", "definitions.*", "security.kind"],
    representations: ["treemap of response sizes by server › tool", "argument vs response bars per tool", "largest individual responses", "definition overhead", "failures and blocked calls"],
    interactions: ["filter by tool (click a tile)", "inspect a call", "drill down server → tool → call"],
    zoom: { run: "server › tool aggregates", phase: "aggregates in range", turn: "largest individual calls", event: "individual calls and RPCs" },
    missing: "Sizes are recorded characters (and bytes where recorded); they are never relabelled as tokens.",
    available: needs("tools"),
    query: (/** @type {any} */ ctx) => ({
      byTool: { from: "tools", where: ctx.where("tools"), range: ctx.range, groupBy: ["server", "name"], groupLimit: 40, measures: { args: ["sum", "args.chars"], result: ["sum", "result.chars"], bytes: ["sum", "result.bytes"], ms: ["sum", "durationMs"], max: ["max", "result.chars"] }, items: false },
      failedBy: { from: "tools", where: ctx.where("tools", { ok: false }), range: ctx.range, groupBy: ["server", "name"], groupLimit: 40, items: false },
      biggest: { from: "tools", where: ctx.where("tools"), range: ctx.range, items: { sort: "result.chars", desc: true, limit: 12 } },
      failed: { from: "tools", where: ctx.where("tools", { ok: false }), range: ctx.range, items: { limit: 20 } },
      blocked: { from: "security", where: ctx.where("security", { kind: "mcp-block" }), range: ctx.range, items: { limit: 20 } },
      definitions: { from: "definitions", where: ctx.where("definitions"), items: { limit: 20 } },
    }),
    render(/** @type {HTMLElement} */ el, /** @type {any} */ data, /** @type {any} */ ctx) {
      const w = ctx.width - 10, groups = data.byTool?.groups || [], servers = [...new Set(groups.map((/** @type {any} */ g) => g.parts?.[0]))];
      const f = ctx.state.filter.tool, failN = new Map((data.failedBy?.groups || []).map((/** @type {any} */ g) => [g.key, g.count]));
      const rows = groups.map((/** @type {any} */ g) => ({ key: g.parts ? `${g.parts[0] || "built-in"} › ${g.parts[1] ?? "(other)"}` : g.key, value: g.measures.result.value || 0, fill: PALETTE[servers.indexOf(g.parts?.[0]) % PALETTE.length], dim: f && g.parts?.[1] !== f,
        act: { "data-act": "filter", "data-key": "tool", "data-value": f === g.parts?.[1] ? "" : g.parts?.[1] || "" }, label: `${g.key}: ${g.count} call(s), ${fmt.chars(g.measures.result.value)} returned, ${fmt.chars(g.measures.args.value)} sent${failN.get(g.key) ? `, ${failN.get(g.key)} failed` : ""}. Click to filter every view to this tool.` }));
      const map = tiles(rows, w, clamp(Math.round(ctx.height - 150), 160, 900), fmt.chars, "MCP response size by server and tool (characters)");
      const totalArgs = sum(groups, (/** @type {any} */ g) => g.measures.args.value), totalRes = sum(groups, (/** @type {any} */ g) => g.measures.result.value);
      const big = (data.biggest?.items || []).filter((/** @type {any} */ t) => t.result?.chars != null);
      const median = big.length ? big[Math.floor(big.length / 2)].result.chars : 0;
      const bigRows = big.map((/** @type {any} */ t) => ({ key: `${t.name} #${t.index}`, value: t.result.chars, fill: t.result.chars > 4 * median ? "var(--uas-warn)" : PALETTE[0], ref: ref("tool", t.index), extra: `${t.args?.chars != null ? `← ${fmt.chars(t.args.chars)} args` : ""}${t.result.bytes != null ? ` · ${fmt.bytes(t.result.bytes)}` : ""}${t.durationMs != null ? ` · ${fmt.ms(t.durationMs)}` : ""}`, label: `${toolLabel(t, ctx)}` }));
      const defs = (data.definitions?.items || []);
      const fails = [...(data.failed?.items || []).map((/** @type {any} */ t) => ({ t: t.t, r: ref("tool", t.index), txt: `✗ ${t.name} failed in ${ctx.sessionLabel(t.session)}` })), ...(data.blocked?.items || []).map((/** @type {any} */ s) => ({ t: s.t, r: ref("security", s.index), txt: `⛔ blocked ${s.server || ""}${s.tool ? ` › ${s.tool}` : ""}: ${s.cause || s.label || ""}` }))].sort((a, b) => a.t - b.t);
      fill(el, [E("div", { class: "uasx-kpis" }, kpi("tool calls", fmt.n(sum(groups, (/** @type {any} */ g) => g.count))), kpi("chars sent as arguments", fmt.n(totalArgs), "recorded", "Recorded character counts"), kpi("chars returned", fmt.n(totalRes), "recorded", "Recorded character counts"), kpi("servers", String(servers.length)), kpi("failed / blocked", `${(data.failed?.total) || 0} / ${(data.blocked?.total) || 0}`)),
        E("h4", null, "Where response volume comes from"), map || note("No measured MCP responses in range."), note("Tile area is proportional to response characters. Faded tiles are outside the tool filter. Click a tile to filter every view."),
        E("h4", null, "Largest individual responses"), bigRows.length ? barList(bigRows, w, fmt.chars, "Largest tool responses") : note("No response sizes recorded."),
        E("h4", null, "Tool definition overhead"), defs.length ? E("table", null, thead("surface", "session", "tools", "deferred", "definition size"), E("tbody", null, defs.map((/** @type {any} */ d) => E("tr", null,
          E("td", null, d.surface ?? ""), E("td", null, ctx.sessionLabel(d.session) ?? ""), E("td", { class: "n" }, `${d.tools ?? "—"}`), E("td", { class: "n" }, `${d.deferred ?? "—"}`),
          E("td", { class: "n" }, d.size != null ? fmt.chars(d.size) : ["not recorded ", prov("unavailable")]))))) : note("No tool catalogue recorded."),
        E("h4", null, "Failures and gateway blocks"), fails.length ? E("ol", { class: "mono", style: "font-size:14px;padding-left:22px" }, fails.map(x => listButton(x.r, `${fmt.clock(x.t)} · ${x.txt}`))) : note("No failed or blocked MCP calls in range.")]);
    },
    describe(/** @type {any} */ data, /** @type {any} */ ctx) {
      const g = [...(data.byTool?.groups || [])].sort((a, b) => (b.measures.result.value || 0) - (a.measures.result.value || 0)), b = data.biggest?.items?.[0];
      return `${g.length} tool(s) in range. ${g[0] ? `${String(g[0].key).replace("(none) › ", "built-in › ")} returned the most (${fmt.chars(g[0].measures.result.value)}).` : ""} ${b?.result?.chars != null ? `Largest single response: ${b.name} with ${fmt.chars(b.result.chars)}.` : ""} ${data.failed?.total || 0} failed, ${data.blocked?.total || 0} blocked.`;
    },
  });

  const economics = view({
    id: "economics", label: "Economics", glyph: "¤",
    categories: ["inference", "cost"], fields: ["calls.cost", "calls.tokens", "sessions.cost", "cost.recorded", "cost.derived"],
    representations: ["cumulative cost curve", "treemap of exclusive cost per session (no double counting)", "per-model cost bars", "most expensive calls", "recorded vs derived totals"],
    interactions: ["inspect an expensive call", "jump to a session", "brush a time range"],
    zoom: { run: "cumulative curve + per-session treemap", phase: "curve in range", turn: "expensive calls", event: "individual call costs" },
    missing: "Derived costs come from recorded per-call units; recorded totals are shown beside them and never summed together. Unpriced calls are counted, not guessed.",
    available: needs("inference"),
    query: (/** @type {any} */ ctx) => ({
      curve: { from: "calls", where: ctx.where("calls"), range: ctx.range, bins: { n: ctx.binsN, cumulative: true }, measures: { cost: ["sum", "cost.value"], input: ["sum", "tokens.input"], cached: ["sum", "tokens.cacheRead"] }, items: false },
      byModel: { from: "calls", where: ctx.where("calls"), range: ctx.range, groupBy: "model", measures: { cost: ["sum", "cost.value"], input: ["sum", "tokens.input"], cached: ["sum", "tokens.cacheRead"] }, items: false },
      top: { from: "calls", where: ctx.where("calls"), range: ctx.range, items: { sort: "cost.value", desc: true, limit: 10 } },
    }),
    render(/** @type {HTMLElement} */ el, /** @type {any} */ data, /** @type {any} */ ctx) {
      const w = ctx.width - 10, h = clamp(Math.round(ctx.height - 150), 180, 900), x0 = 64, x1 = w - 10, y0 = 10, y1 = h - 22;
      const bins = data.curve?.bins || [], last = bins[bins.length - 1]?.measures?.cost?.cumulative || 0;
      const x = scale(ctx.range, [x0, x1]), y = scale([0, Math.max(1e-9, last)], [y1, y0]);
      const path = bins.map((/** @type {any} */ b, /** @type {number} */ i) => `${i ? "L" : "M"}${r1(x(b.t0))},${r1(y((b.measures.cost.cumulative || 0) - (b.measures.cost.value || 0)))}L${r1(x(b.t1))},${r1(y(b.measures.cost.cumulative || 0))}`).join("");
      const ticks = [0.25, 0.5, 0.75, 1].map(k => [S("line", { x1: x0, x2: x1, y1: r1(y(last * k)), y2: r1(y(last * k)), stroke: "currentColor", opacity: ".08" }), S("text", { class: "dim mono", x: x0 - 4, y: r1(y(last * k) + 4), "text-anchor": "end" }, fmt.aic(last * k))]);
      const top = (data.top?.items || []).filter((/** @type {any} */ c) => c.cost?.value != null);
      const stars = top.map((/** @type {any} */ c) => item(ref("call", c.index), callLabel(c, ctx), glyphAt("star", x(c.t), y1 - 8, 7, ctx.modelColor(c.model))));
      const curve = last ? svgEl(w, h, "Cumulative derived cost over time", S("rect", { "data-brush": true, x: x0, y: 0, width: x1 - x0, height: h, fill: "transparent" }), ticks, axis(ctx, x0, x1, y1, 22),
        S("path", { d: `${path}L${r1(x1)},${r1(y(last))}`, fill: "none", stroke: "var(--uas-sel)", "stroke-width": 3 }), S("g", { "data-lane": "expensive", tabindex: "0", "aria-label": "Most expensive calls" }, stars), playhead(ctx, x0, x1, y0, y1))
        : note("No priced inference calls in range: cost is unavailable rather than zero.");
      // exclusive cost per agent session sums to the run total without double counting
      const sess = (ctx.struct.sessions || []).filter((/** @type {any} */ s) => (s.kind === "agent" || s.kind === "subagent") && (!ctx.state.session || descOf(ctx, ctx.state.session).has(s.id)));
      const tm = tiles(sess.map((/** @type {any} */ s, /** @type {number} */ i) => ({ key: s.label, value: s.cost?.exclusive?.value || 0, fill: ctx.modelColor(s.model), act: { "data-session": s.id ?? "" }, label: `${s.label}: ${fmt.aic(s.cost?.exclusive?.value)} exclusive (${s.cost?.exclusive?.calls ?? 0} calls${s.cost?.exclusive?.missing ? `, ${s.cost.exclusive.missing} unpriced` : ""}); ${fmt.aic(s.cost?.inclusive?.value)} including children. Click to focus.` })), Math.min(w, 1100), 180, fmt.aic, "Exclusive cost per agent session");
      const models = (data.byModel?.groups || []).map((/** @type {any} */ g) => ({ key: g.key, value: g.measures.cost.n ? g.measures.cost.value : null, fill: ctx.modelColor(g.key), extra: g.measures.input.value ? `· cache ${fmt.pct((g.measures.cached.value || 0) / g.measures.input.value)} of input` : "", label: `${g.key}: ${g.measures.cost.n ? fmt.aic(g.measures.cost.value) : "cost not recorded"}` })).sort((/** @type {any} */ a, /** @type {any} */ b) => (b.value || 0) - (a.value || 0));
      const c = ctx.struct.cost?.[0] || {}, rec = (ctx.struct.cost || []).flatMap((/** @type {any} */ k) => k.recorded || []);
      const allIn = sum(bins, (/** @type {any} */ b) => b.measures.input.value), allCached = sum(bins, (/** @type {any} */ b) => b.measures.cached.value);
      fill(el, [E("div", { class: "uasx-kpis" }, kpi("derived from calls", fmt.aic(sum(ctx.struct.cost || [], (/** @type {any} */ k) => k.derived?.value)), "derived", "Sum of recorded per-call AIC units"), rec.map((/** @type {any} */ r) => kpi(r.label, fmt.aic(r.value), "recorded", r.source)), kpi("of input served from cache", allIn ? fmt.pct(allCached / allIn) : "—", allIn ? "recorded" : "unavailable"), kpi("calls unpriced", String(c.derived?.missing ?? 0))),
        E("h4", null, "Where cost accumulates"), curve, note("Step curve of cumulative derived cost; ★ marks the most expensive calls. Brush to zoom into a burst."),
        E("h4", null, "Cost by session (exclusive, sums to the total)"), tm || note("No session costs."),
        E("h4", null, "Cost by model"), models.length ? barList(models, Math.min(w, 1100), fmt.aic, "Cost by model") : null,
        E("h4", null, "Most expensive calls"), top.length ? barList(top.map((/** @type {any} */ c) => ({ key: `${ctx.sessionLabel(c.session)} · ${c.model}`, value: c.cost.value, fill: ctx.modelColor(c.model), ref: ref("call", c.index), extra: `· in ${fmt.tok(c.tokens?.input)}`, label: callLabel(c, ctx) })), Math.min(w, 1100), fmt.aic, "Most expensive calls") : note("No priced calls.")]);
    },
    describe(/** @type {any} */ data, /** @type {any} */ ctx) {
      const t = data.top?.items?.[0], bins = data.curve?.bins || [];
      const total = bins[bins.length - 1]?.measures?.cost?.cumulative;
      const s = [...(ctx.struct.sessions || [])].filter((/** @type {any} */ x) => x.cost?.exclusive?.value).sort((a, b) => b.cost.exclusive.value - a.cost.exclusive.value)[0];
      return `${total ? `${fmt.aic(total)} derived cost in range.` : "Cost unavailable in range."} ${s ? `${s.label} spent the most (${fmt.aic(s.cost.exclusive.value)} exclusive).` : ""} ${t?.cost?.value != null ? `Most expensive call: ${t.model} in ${ctx.sessionLabel(t.session)} at ${fmt.clock(t.t)} (${fmt.aic(t.cost.value)}).` : ""}`;
    },
  });

  const SEC_ROWS = [
    { id: "network", label: "Network / firewall", from: "network", glyph: "diamond" },
    { id: "security", label: "Policy & gateway", from: "security", glyph: "square" },
    { id: "safe", label: "Safe outputs", from: "safeOutputs", glyph: "circle" },
    { id: "routing", label: "Routing policy", from: "routing", glyph: "triangle" },
    { id: "audit", label: "Audit / provenance", from: "events", glyph: "star" },
  ];
  const security = view({
    id: "security", label: "Security", glyph: "⛨",
    categories: ["network", "security", "safe-output", "routing", "audit"], fields: ["network.verdict", "network.host", "security.kind", "security.severity", "safeOutputs.status", "routing.kind", "events.cat"],
    representations: ["intervention strip per control", "destination table by verdict", "safe-output pipeline (request → execution → result)", "trigger → control → session list"],
    interactions: ["inspect an intervention", "jump to the affected session", "filter by text (host, tool)"],
    zoom: { run: "counts per control", phase: "intervention strip", turn: "individual interventions", event: "individual decisions" },
    missing: "Only recorded decisions are shown; payloads are never displayed, only sizes and hosts that survived sanitization.",
    available: () => true,
    query: (/** @type {any} */ ctx) => ({
      network: { from: "network", where: ctx.where("network"), range: ctx.range, items: { limit: ctx.budget } },
      hosts: { from: "network", where: ctx.where("network"), range: ctx.range, groupBy: ["host", "verdict"], groupLimit: 30, items: false },
      security: { from: "security", where: ctx.where("security"), range: ctx.range, items: { limit: ctx.budget } },
      safe: { from: "safeOutputs", where: ctx.where("safeOutputs"), range: ctx.range, items: { limit: 60 } },
      routing: { from: "routing", where: ctx.where("routing", { kind: "policy" }), range: ctx.range, items: { limit: 40 } },
      audit: { from: "events", where: ctx.where("events", { cat: "audit" }), range: ctx.range, items: { limit: 60 } },
    }),
    render(/** @type {HTMLElement} */ el, /** @type {any} */ data, /** @type {any} */ ctx) {
      const w = ctx.width - 10, x0 = GUTTER, x1 = w - 10, RH = clamp(Math.floor(((ctx.height || 0) - 150) / SEC_ROWS.length), 40, 96), h = SEC_ROWS.length * RH + 26, x = scale(ctx.range, [x0, x1]);
      const bad = (/** @type {any} */ e) => e.verdict === "blocked" || e.severity === "blocked" || e.status === "failed" || e.kind === "mcp-block" || e.kind === "network-block";
      const lanes = SEC_ROWS.map((r, i) => {
        const its = data[r.id]?.items || [], y = i * RH + RH / 2;
        const dots = its.map((/** @type {any} */ e) => {
          const blocked = bad(e), from = r.id === "safe" ? "safeOutputs" : r.id === "audit" ? "events" : r.from;
          const label = r.id === "network" ? `${e.verdict || e.decision || "observed"} ${e.method || ""} ${e.host || "?"}${e.status ? ` (${e.status})` : ""}` : r.id === "security" ? `${e.severity || ""} ${e.label || e.kind}${e.tool ? ` · ${e.tool}` : ""}${e.host ? ` · ${e.host}` : ""} in ${ctx.sessionLabel(e.session)}${e.cause ? ` — cause: ${e.cause}` : ""}` : r.id === "safe" ? `safe output ${e.type}: ${e.status || "pending"}${e.staged ? " (staged)" : ""}` : r.id === "routing" ? `routing policy ${e.from || ""} → ${e.to || ""} (${e.source || "source n/a"})` : `${e.type}`;
          return item(itemRef(from, e), `${fmt.clock(e.t)} ${label}`, glyphAt(blocked ? "cross" : r.glyph, x(e.t), y, blocked ? 8 : 5, blocked ? BAD : r.id === "safe" ? OK : FAINT));
        });
        const total = data[r.id]?.total || 0, nBad = its.filter(bad).length;
        return S("g", { "data-lane": r.id, tabindex: "0", role: "group", "aria-label": `${r.label}: ${total} event(s), ${nBad} intervention(s)` },
          S("rect", { class: "lane-bg", "data-brush": true, x: x0, y: i * RH + 2, width: x1 - x0, height: RH - 4, fill: "currentColor", opacity: ".03" }),
          S("text", { x: 8, y: y + 5 }, r.label),
          S("text", { class: "dim mono", x: x0 - 8, y: y + 5, "text-anchor": "end" }, `${total}${nBad ? ` · ${nBad}✗` : ""}`),
          dots,
          data[r.id]?.truncated ? S("text", { class: "dim", x: x1, y: i * RH + 12, "text-anchor": "end" }, `top ${its.length} of ${total}`) : null);
      });
      const strip = svgEl(w, h, "Security controls over time; crosses are interventions", lanes, axis(ctx, x0, x1, h - 26, 22), playhead(ctx, x0, x1, 0, h - 26));
      const hosts = new Map();
      for (const g of data.hosts?.groups || []) { const [host, verdict] = g.parts || [g.key, ""]; const o = hosts.get(host) || hosts.set(host, { host, allowed: 0, blocked: 0, other: 0 }).get(host); o[verdict === "blocked" ? "blocked" : verdict === "allowed" ? "allowed" : "other"] += g.count; }
      const hostRows = [...hosts.values()].sort((a, b) => b.blocked - a.blocked || (b.allowed + b.other) - (a.allowed + a.other));
      const sec = (data.security?.items || []).filter(bad);
      const pipe = (data.safe?.items || []).map((/** @type {any} */ s) => {
        const step = (/** @type {any} */ v, /** @type {string} */ l) => E("span", { title: l }, `${v ? "●" : "○"} ${l}`);
        return listButton(itemRef("safeOutputs", s), `${fmt.clock(s.t)} `, E("b", null, s.type || "output"), " ", step(s.request, "requested"), " → ", step(s.execution, "executed"),
          ` → ${s.status === "failed" ? "✗ failed" : s.status === "success" ? "✓ applied" : "… no result recorded"}${s.staged ? " (staged)" : ""}`);
      });
      fill(el, [E("div", { class: "uasx-kpis" }, kpi("network requests", String(data.network?.total || 0)), kpi("blocked destinations", String(hostRows.filter(r => r.blocked).length)), kpi("policy / gateway decisions", String(data.security?.total || 0)), kpi("safe outputs", String(data.safe?.total || 0)), kpi("audit checkpoints", String(data.audit?.total || 0))),
        E("h4", null, "When controls intervened"), strip, note("✗ marks a blocked or failed operation; other marks are observed decisions. Shape identifies the control, so the strip reads without colour."),
        E("h4", null, "Which operation triggered them"), sec.length ? E("table", null, thead("time", "control", "operation", "session", "cause"), E("tbody", null, sec.map((/** @type {any} */ e) => E("tr", { "data-ref": itemRef("security", e) ?? "", tabindex: "-1" },
          E("td", { class: "mono" }, fmt.clock(e.t)), E("td", null, e.kind ?? ""), E("td", { class: "mono" }, [e.server, e.tool, e.host].filter(Boolean).join(" › ") || e.label || "—"),
          E("td", null, E("button", { type: "button", "data-session": e.session || "" }, ctx.sessionLabel(e.session) ?? "")), E("td", null, e.cause || "not recorded"))))) : note("No blocking policy or gateway decisions recorded in range."),
        E("h4", null, "Network destinations"), hostRows.length ? [E("table", null, thead("host", "allowed", "blocked", "other"), E("tbody", null, hostRows.slice(0, 16).map(r => E("tr", null,
          E("td", { class: "mono" }, `${r.blocked ? "⛔ " : ""}${r.host ?? ""}`), E("td", { class: "n" }, String(r.allowed)), E("td", { class: "n" }, String(r.blocked)), E("td", { class: "n" }, String(r.other)))))),
          hostRows.length > 16 ? note(`${hostRows.length - 16} more destinations aggregated.`) : null] : note("No network activity recorded."),
        E("h4", null, "Safe-output pipeline"), pipe.length ? E("ol", { style: "font-size:15px;padding-left:22px" }, pipe) : note("No safe outputs recorded.")]);
    },
    describe(/** @type {any} */ data, /** @type {any} */ ctx) {
      const blockedNet = (data.network?.items || []).filter((/** @type {any} */ e) => e.verdict === "blocked"), sec = (data.security?.items || []).filter((/** @type {any} */ e) => e.severity === "blocked");
      const failed = (data.safe?.items || []).filter((/** @type {any} */ s) => s.status === "failed").length;
      return `${data.network?.total || 0} network request(s), ${blockedNet.length} blocked${blockedNet[0] ? ` (first: ${blockedNet[0].host} at ${fmt.clock(blockedNet[0].t)})` : ""}. ${sec.length} blocking policy decision(s)${sec[0] ? `, first ${sec[0].kind} in ${ctx.sessionLabel(sec[0].session)}` : ""}. ${data.safe?.total || 0} safe output(s), ${failed} failed. ${data.audit?.total || 0} audit checkpoint(s).`;
    },
  });

  // ---------- chat ----------
  // The whole trace as one scrolling conversation: agents speak on the left, the world (prompts, tools, controls)
  // answers on the right, and the free column opposite each bubble carries a small infographic of that message's
  // measured numbers. Bubbles describe sizes and outcomes only; recorded payload text is never shown or invented.
  const CAST = ["🦊", "🐙", "🦉", "🐝", "🐢", "🦄", "🐧", "🐳", "🦔", "🐸", "🐞", "🦋"];
  const CHAT_CSS = `
.uasx-chat { display: grid; gap: 0; padding: 2px 4px 32px; font-size: 15px; }
.uasx-chat-cast { display: flex; flex-wrap: wrap; gap: 6px; margin: 2px 0 10px; }
.uasx-chat-cast > [data-ref] { display: inline-flex; align-items: center; gap: 6px; padding: 2px 10px 2px 3px; border-radius: 999px; font-size: 13px; cursor: pointer;
  border: 1px solid color-mix(in srgb, var(--c) 55%, transparent); background: color-mix(in srgb, var(--c) 14%, transparent); }
.uasx-chat-cast small { color: var(--uas-dim); font-family: var(--mono, monospace); }
.uasx-chat-row { --g: 10px; display: grid; grid-template-columns: minmax(0, 1fr) var(--spine, 56px) minmax(0, 1fr); align-items: center; }
.uasx-chat-row.cont { --g: 3px; }
.uasx-chat-row[data-side="c"] { --g: 12px; }
.uasx-chat-msg, .uasx-chat-info, .uasx-chat-chip { margin-top: var(--g); }
.uasx-chat-msg { display: flex; align-items: flex-end; gap: 8px; min-width: 0; grid-row: 1; }
.uasx-chat-info { display: flex; flex-wrap: wrap; align-items: center; gap: 4px 10px; min-width: 0; overflow: hidden; grid-row: 1; padding: 0 12px; font: 11px/1.4 var(--mono, monospace); color: var(--uas-dim); }
.uasx-chat-info svg, .uasx-chat-chip svg { display: inline-block; vertical-align: middle; flex: none; }
.uasx-chat-info span { white-space: nowrap; }
.uasx-chat-info > svg + svg, .uasx-chat-info span svg { margin: 1px 0; }
.uasx-chat-row[data-side="l"] .uasx-chat-msg { grid-column: 1; }
.uasx-chat-row[data-side="l"] .uasx-chat-info { grid-column: 3; }
.uasx-chat-row[data-side="r"] .uasx-chat-msg { grid-column: 3; flex-direction: row-reverse; }
.uasx-chat-row[data-side="r"] .uasx-chat-info { grid-column: 1; justify-content: flex-end; }
.uasx-chat-spine { grid-column: 2; grid-row: 1; align-self: stretch; position: relative; min-height: 18px; }
.uasx-chat-lanes { position: absolute; left: 6px; top: 0; height: 100%; }
.uasx-chat-spine i { position: absolute; left: calc(6px + var(--x)); top: calc(50% + var(--g) / 2); width: 11px; height: 11px; margin: -5.5px 0 0 -5.5px; border-radius: 50%; background: var(--c);
  box-shadow: 0 0 0 3px color-mix(in srgb, var(--c) 30%, transparent); }
.uasx-chat-row[data-side="c"] .uasx-chat-spine i { top: 50%; }
.uasx-chat-info time { color: var(--uas-dim); font-size: 10px; }
.uasx-chat-row[data-side="r"] .uasx-chat-info time { order: 99; }
.uasx-chat-av { flex: none; width: 34px; height: 34px; border-radius: 50%; display: grid; place-items: center; font-size: 19px; line-height: 1;
  background: color-mix(in srgb, var(--c) 22%, transparent); border: 2px solid color-mix(in srgb, var(--c) 70%, transparent); }
.uasx-chat-row:is(.cont, .same) .uasx-chat-av { visibility: hidden; height: 0; border-width: 0; }
.uasx-chat-bubble { position: relative; min-width: 0; max-width: 100%; padding: 6px 13px 7px; border-radius: 18px; cursor: pointer; overflow-wrap: anywhere;
  background: color-mix(in srgb, var(--c) 15%, transparent); border: 1px solid color-mix(in srgb, var(--c) 45%, transparent); }
.uasx-chat-row[data-side="l"]:not(.cont) .uasx-chat-bubble { border-bottom-left-radius: 5px; }
.uasx-chat-row[data-side="r"]:not(.cont) .uasx-chat-bubble { border-bottom-right-radius: 5px; }
.uasx-chat-who { font-size: 12px; font-weight: 650; color: color-mix(in srgb, var(--c) 70%, currentColor); margin-bottom: 1px; }
.uasx-chat-who small { font-weight: 400; color: var(--uas-dim); font-family: var(--mono, monospace); margin-left: 6px; }
.uasx-chat-row.cont .uasx-chat-who { display: none; }
.uasx-chat-meta { font: 12px/1.35 var(--mono, monospace); color: var(--uas-dim); }
.uasx-chat-bad { color: var(--uas-bad); font-weight: 600; }
.uasx-chat-chip { grid-row: 1; grid-column: 1; justify-self: end; margin-right: 10px; padding: 3px 14px; border-radius: 999px; font-size: 13px; cursor: pointer; text-align: center;
  background: color-mix(in srgb, var(--c, currentColor) 10%, transparent); border: 1px dashed color-mix(in srgb, var(--c, currentColor) 45%, transparent); }
.uasx-chat-chip.lane { grid-column: 3; justify-self: start; margin: var(--g) 0 0 10px; }
.uasx-chat-chip.gap { cursor: default; border-style: none; background: none; color: var(--uas-dim); font-size: 12px; }
.uasx-chat-chip svg { margin-left: 6px; }
.uasx-chat-chip small { color: var(--uas-dim); margin-left: 4px; }
.uasx-chat-sticker { font-size: 22px; line-height: 1; }
.uasx-chat-typing { display: none; gap: 3px; margin-left: 8px; vertical-align: middle; }
.uasx-chat-typing i { width: 6px; height: 6px; border-radius: 50%; background: currentColor; opacity: .5; }
.uasx-chat .uasx-future { opacity: .26; }
.uasx-chat .uasx-future .uasx-chat-av { filter: grayscale(1); }
.uasx-chat .uasx-next { opacity: .62; }
.uasx-chat .uasx-next .uasx-chat-typing { display: inline-flex; }
.uasx-chat [data-ref].sel { outline: 2px solid var(--uas-sel); outline-offset: 2px; }
.uasx-chat [data-ref].hl { outline: 2px dashed var(--uas-hi); outline-offset: 2px; }
.uasx-chat [data-ref]:focus-visible { outline: 2px solid var(--uas-sel); outline-offset: 2px; }
.uasx-chat.narrow .uasx-chat-row { grid-template-columns: var(--spine, 44px) minmax(0, 1fr); }
.uasx-chat.narrow .uasx-chat-spine { grid-column: 1; }
.uasx-chat.narrow .uasx-chat-msg, .uasx-chat.narrow .uasx-chat-chip { grid-column: 2 !important; flex-direction: row !important; justify-self: start; margin-left: 8px; margin-right: 0; }
.uasx-chat.narrow .uasx-chat-info { display: none; }
@media (prefers-reduced-motion: no-preference) {
  .uasx-chat-row { transition: opacity .3s ease, transform .3s ease; }
  .uasx-chat .uasx-future { transform: translateY(5px); }
  .uasx-chat-typing i { animation: uasx-chat-bounce 1.1s infinite ease-in-out; }
  .uasx-chat-typing i:nth-child(2) { animation-delay: .15s; } .uasx-chat-typing i:nth-child(3) { animation-delay: .3s; }
  @keyframes uasx-chat-bounce { 0%, 70%, 100% { transform: translateY(0); opacity: .35; } 35% { transform: translateY(-4px); opacity: .95; } }
}`;
  /** Injects the chat styles once per document (no-op when rendering into a detached string target). */
  function chatCss(/** @type {any} */ el) {
    const doc = el?.ownerDocument;
    if (!doc?.head || doc.getElementById("uasx-chat-css")) return;
    const s = doc.createElement("style");
    s.id = "uasx-chat-css";
    s.textContent = CHAT_CSS;
    doc.head.appendChild(s);
  }
  /** Who is speaking: each agent session gets a stable avatar and colour; other sessions speak for their nearest agent. */
  function chatCast(/** @type {any} */ ctx) {
    const agents = [...(ctx.struct.sessions || [])].filter((/** @type {any} */ s) => s.kind === "agent" || s.kind === "subagent").sort((a, b) => a.start - b.start);
    const byId = new Map();
    let k = 0;
    agents.forEach((/** @type {any} */ s, /** @type {number} */ i) => byId.set(s.id, { id: s.id, s, emoji: s.kind === "agent" ? "🤖" : CAST[k++ % CAST.length], color: PALETTE[i % PALETTE.length], name: s.label }));
    const of = (/** @type {string} */ id) => {
      for (let cur = id, d = 0; cur && d < 32; cur = ctx.sessions.get(cur)?.parent, d++) if (byId.has(cur)) return byId.get(cur);
      return { id: id || "", s: ctx.sessions.get(id), emoji: "⚙️", color: "#999999", name: ctx.sessionLabel(id) };
    };
    return { agents: [...byId.values()], of };
  }
  const WORLD = /** @type {Record<string, any>} */ ({
    user: { emoji: "🧑‍💻", name: "user", color: "#E69F00" }, system: { emoji: "📜", name: "system", color: "#999999" },
    tool: { emoji: "🔧", name: "tool", color: "#56B4E9" }, mcp: { emoji: "🔌", name: "MCP", color: "#0072B2" },
    guard: { emoji: "🛡️", name: "guard", color: "#D55E00" }, firewall: { emoji: "🧱", name: "firewall", color: "#D55E00" },
    safe: { emoji: "📬", name: "safe outputs", color: "#009E73" }, squeeze: { emoji: "🗜️", name: "compaction", color: "#CC79A7" },
    retry: { emoji: "🔁", name: "retry", color: "#E69F00" },
  });
  // feed() builds plain virtual nodes with the shared E / S helpers (pure, so describe() and tests need no DOM);
  // render() materialises them with fill(), which creates elements and text nodes and never parses markup.
  /** @typedef {{ tag: string, ns?: string, attrs: Record<string, any>, kids: any[] }} VNode */
  const bad = (/** @type {string} */ text) => E("span", { class: "uasx-chat-bad" }, text);
  // small inline infographics (decorative: every number is also in the bubble's accessible label)
  const chatRing = (/** @type {number} */ f) => {
    const r = 13, C = 2 * Math.PI * r, col = f >= 0.8 ? BAD : f >= 0.6 ? WARN : OK;
    return S("svg", { width: 38, height: 38, viewBox: "-19 -19 38 38", "aria-hidden": "true" },
      S("circle", { r, fill: "none", stroke: "currentColor", "stroke-opacity": ".15", "stroke-width": 5 }),
      S("circle", { r, fill: "none", stroke: col, "stroke-width": 5, "stroke-linecap": "round", "stroke-dasharray": `${r1(C * clamp(f, 0, 1))} ${r1(C)}`, transform: "rotate(-90)" }),
      S("text", { y: 3.5, "text-anchor": "middle", style: "font-size:9.5px" }, `${Math.round(f * 100)}%`));
  };
  const chatBar = (/** @type {{ v: number, fill: string }[]} */ parts, /** @type {number} */ max, w = 96, h = 9) => {
    let x = 0;
    const segs = parts.filter(p => p.v > 0).map(p => { const pw = Math.max(1.5, (p.v / Math.max(1, max)) * w); const seg = S("rect", { x: r1(x), width: r1(pw), height: h, rx: 2, fill: p.fill }); x += pw; return seg; });
    return S("svg", { width: w, height: h, "aria-hidden": "true" }, S("rect", { width: w, height: h, rx: 2, fill: "currentColor", opacity: ".08" }), segs);
  };
  const bars = (/** @type {any} */ top, /** @type {any} */ bottom) => E("span", null, top, E("br", null), bottom);

  /**
   * Git-graph lanes for the chat spine: each agent holds one parallel lane for its lifetime (lowest free lane, so
   * concurrent subagents sit side by side), forks from its parent's lane when it joins and merges back when it ends.
   * spine(row) is stateful and must be called in row order.
   */
  function chatLanes(/** @type {any[]} */ agents, /** @type {any} */ cast, /** @type {number} */ t0) {
    const ends = /** @type {number[]} */ ([]), L = new Map();
    for (const a of [...agents].sort((p, q) => p.s.start - q.s.start)) {
      const end = a.s.open || a.s.end == null ? Infinity : a.s.end;
      let i = ends.findIndex(e => e <= a.s.start);
      if (i < 0) i = ends.length;
      ends[i] = end;
      L.set(a.id, { i, color: a.color, start: a.s.start, end, parent: a.s.parent ? cast.of(a.s.parent).id : null });
    }
    const width = Math.max(1, ends.length), LW = Math.max(4, Math.min(14, 140 / Math.max(1, width - 1)));
    const X = (/** @type {number} */ i) => 6 + i * LW, W = X(width - 1) + 6, px = Math.max(44, W + 18);
    const alive = new Set([...L].filter(([, l]) => l.start < t0 && l.end > t0).map(([id]) => id));
    const line = (/** @type {string} */ d, /** @type {string} */ c) => S("path", { d, fill: "none", stroke: c, "stroke-width": 2.5, "stroke-linecap": "round", "vector-effect": "non-scaling-stroke" });
    // Straight lanes are CSS backgrounds rather than SVG paths so a long transcript stays cheap to paint.
    const rail = (/** @type {number} */ x, /** @type {string} */ c, dash = false) => `${dash ? `repeating-linear-gradient(${c} 0 2px, transparent 2px 7px)` : `linear-gradient(${c}, ${c})`} ${r1(6 + x - 1.25)}px 0 / 2.5px 100% no-repeat`;
    const curve = (/** @type {number} */ a, /** @type {number} */ b) => `M${a},0C${a},50 ${b},50 ${b},100`;
    const spine = (/** @type {any} */ r, gapRow = false) => {
      for (const id of [...alive]) if (L.get(id).end < r.t) alive.delete(id);
      for (const [id, l] of L) if (!alive.has(id) && l.start <= r.t && l.end > r.t && id !== r.fork) alive.add(id);
      let path = /** @type {VNode | null} */ (null), dot = /** @type {{ x: number, c: string } | null} */ (null);
      const rails = /** @type {string[]} */ ([]);
      const ev = L.get(r.fork || r.merge), pl = ev?.parent != null ? L.get(ev.parent) : null;
      if (ev) {
        const x = X(ev.i), p = pl ? X(pl.i) : null;
        if (r.fork) { path = line(p != null ? curve(p, x) : `M${x},50V100`, ev.color); alive.add(r.fork); }
        else { path = line(p != null ? curve(x, p) : `M${x},0V50`, ev.color); alive.delete(r.merge); }
        dot = { x: p != null ? (x + p) / 2 : x, c: ev.color };
      }
      for (const id of alive) if (id !== r.fork) { const l = L.get(id); rails.push(rail(X(l.i), l.color, gapRow)); }
      if (!path && !rails.length) rails.push(rail(X(0), "var(--uas-line)", true));
      if (!dot && !gapRow && (r.sid || r.side !== "c")) {
        const o = L.get(cast.of(r.sid).id);
        dot = o ? { x: X(o.i), c: o.color } : { x: X(0), c: r.who?.color || "#999999" };
      }
      return E("div", { class: "uasx-chat-spine", "aria-hidden": "true", style: rails.length ? `background:${rails.join(", ")}` : null },
        path ? S("svg", { class: "uasx-chat-lanes", width: W, height: "100%", viewBox: `0 0 ${W} 100`, preserveAspectRatio: "none" }, path) : null,
        dot ? E("i", { style: `--x:${r1(dot.x)}px;--c:${dot.c}` }) : null);
    };
    return { width, px, spine };
  }

  const chat = view({
    id: "chat", label: "Chat", glyph: "💬",
    categories: ["inference", "tool", "mcp", "turn", "delegation", "context", "security", "network", "safe-output", "reliability"],
    fields: ["calls.tokens", "calls.window", "calls.cost", "tools.args.chars", "tools.result.chars", "footprint.chars", "sessions", "security", "network.verdict", "safeOutputs.status", "compactions", "resets", "retries"],
    representations: ["one scrolling conversation of the whole trace", "agents on the left, prompts, tools and controls on the right", "per-message infographic opposite each bubble (shapes only, numbers stay in the bubble): context gauge, token stack, payload bars, compaction squeeze", "join, finish and phase chips; quiet-gap dividers"],
    interactions: ["scroll up and down", "click a bubble to inspect it (double-click seeks)", "click a cast chip to inspect an agent", "follows the playhead while playing; future messages fade with a typing indicator"],
    zoom: { run: "most significant messages per kind (truncation noted)", phase: "messages in range", turn: "every message in range", event: "every message in range" },
    missing: "Message text is never shown or invented: bubbles state recorded sizes, models, durations and outcomes. Unrecorded values read 'unavailable'; zero-size replies are omitted.",
    lifecycle: "stateless: builds DOM nodes on each render (no markup strings); no timers or listeners",
    available: () => true,
    query(/** @type {any} */ ctx) {
      const q = (/** @type {string} */ from, /** @type {number} */ limit, /** @type {any} */ extra = undefined) => ({ from, where: ctx.where(from, extra), range: ctx.range, items: { limit } });
      return {
        calls: q("calls", 160), tools: q("tools", 160), words: q("footprint", 120),
        security: q("security", 40), blocked: q("network", 40, { verdict: "blocked" }), safe: q("safeOutputs", 40),
        compactions: q("compactions", 20), resets: q("resets", 20), retries: q("retries", 40),
      };
    },
    /** Merges the collections into one time-ordered list of rows; head, body, meta and info are text or virtual nodes. */
    feed(/** @type {any} */ data, /** @type {any} */ ctx) {
      const cast = chatCast(ctx), rows = /** @type {any[]} */ ([]);
      const its = (/** @type {string} */ k) => data?.[k]?.items || [];
      const calls = its("calls"), tools = its("tools");
      const maxTok = Math.max(1, ...calls.map((/** @type {any} */ c) => (n(c.tokens?.prompt) || 0) + (n(c.tokens?.output) || 0)));
      const maxPay = Math.max(1, ...tools.map((/** @type {any} */ x) => Math.max(n(x.args?.chars) || 0, n(x.result?.chars) || 0)));
      const words = its("words").filter((/** @type {any} */ w) => !(w.part === "generated content" && w.chars === 0));
      const maxWords = Math.max(1, ...words.map((/** @type {any} */ w) => n(w.chars) || 0));
      const say = (/** @type {any} */ r) => rows.push(r);
      for (const c of calls) {
        const who = cast.of(c.session), tk = c.tokens || {}, prompt = n(tk.prompt), out = n(tk.output), cached = n(tk.cacheRead) || 0;
        const f = prompt != null && c.window ? prompt / c.window : null;
        const info = [
          f != null ? chatRing(f) : null,
          prompt != null ? chatBar([{ v: cached, fill: OK }, { v: Math.max(0, prompt - cached), fill: "var(--uas-sel)" }, { v: out || 0, fill: WARN }], maxTok) : null,
        ];
        say({ t: c.t, sid: c.session, side: "l", who, key: `a:${who.id}`, ref: ref("call", c.index), label: callLabel(c, ctx),
          head: who.name, sub: c.model && c.model !== who.s?.model ? c.model : "",
          body: `🧠 ${prompt != null ? `read ${fmt.tok(prompt)}, wrote ${fmt.tok(out)}` : "inference call (tokens unavailable)"}${c.flag ? " ⚠️" : ""}`,
          meta: [c.latencyMs != null ? fmt.ms(c.latencyMs) : "", c.cost?.value != null ? fmt.aic(c.cost.value) : ""].filter(Boolean).join(" · "), info });
      }
      for (const x of tools) {
        const w = x.server ? WORLD.mcp : WORLD.tool, a = n(x.args?.chars), r = n(x.result?.chars);
        const sub = x.delegate ? cast.of(x.delegate) : null;
        const outcome = x.open ? "⏳ no reply recorded" : x.ok === false ? bad("✗ failed") : x.ok ? "✓" : "outcome unknown";
        const info = sub || (a == null && r == null) ? null : bars(chatBar([{ v: a || 0, fill: "var(--uas-sel)" }], maxPay), chatBar([{ v: r || 0, fill: x.ok === false ? BAD : "#E69F00" }], maxPay));
        say({ t: x.t, sid: x.session, side: "r", who: w, key: `t:${x.server || ""}`, ref: ref("tool", x.index), label: toolLabel(x, ctx), delegate: x.ok === false ? null : x.delegate,
          head: `${w.emoji} ${x.name || "tool"}`,
          body: [outcome, sub ? ` ⑂ started ${sub.emoji} ${sub.name}` : ` ${a != null ? fmt.chars(a) : "args unavailable"} → ${r != null ? fmt.chars(r) : "result unavailable"}`],
          meta: x.durationMs != null ? fmt.ms(x.durationMs) : "", info });
      }
      for (const w of words) {
        const agentSide = w.part === "generated content" || w.part === "reasoning";
        const who = agentSide ? cast.of(w.session) : /user/.test(w.part) ? WORLD.user : WORLD.system;
        const verb = w.part === "generated content" ? "💬 replied" : w.part === "reasoning" ? "💭 reasoned" : /user/.test(w.part) ? `📝 ${w.part}` : `📜 ${w.part}`;
        say({ t: w.t, sid: w.session, side: agentSide ? "l" : "r", who, key: agentSide ? `a:${who.id}` : `w:${who.name}`, ref: w.i != null ? ref("event", w.i) : "",
          label: `${w.part} in ${ctx.sessionLabel(w.session)} at ${fmt.clock(w.t)}: ${fmt.chars(w.chars)}`,
          head: agentSide ? who.name : `${who.emoji} ${who.name}`, body: `${verb} · ${fmt.chars(w.chars)}`, meta: "",
          info: w.chars != null ? chatBar([{ v: w.chars, fill: cast.of(w.session).color }], maxWords) : null });
      }
      for (const e of its("security")) {
        const blocked = e.severity === "blocked";
        say({ t: e.t, sid: e.session, side: "r", who: WORLD.guard, key: "w:guard", ref: itemRef("security", e), label: `${e.severity || ""} ${e.label || e.kind} in ${ctx.sessionLabel(e.session)}${e.cause ? `, cause ${e.cause}` : ""}`,
          head: "🛡️ guard", sub: e.kind || "", body: blocked ? bad(`⛔ ${e.label || e.kind}`) : e.label || e.kind,
          meta: [blocked ? "" : e.severity || "observed", e.cause ? `cause: ${e.cause}` : ""].filter(Boolean).join(" · "), info: null });
      }
      for (const e of its("blocked")) {
        say({ t: e.t, side: "r", who: WORLD.firewall, key: "w:firewall", ref: itemRef("network", e), label: `firewall blocked ${e.method || ""} ${e.host || "unknown host"}${e.status ? ` (${e.status})` : ""}`,
          head: "🧱 firewall", body: [bad("🚫 blocked"), ` ${e.method || ""} `, E("span", { class: "mono" }, e.host || "unknown host")], meta: e.status ? `HTTP ${e.status}` : "", info: null });
      }
      for (const s of its("safe")) {
        const ok = s.status === "success", failed = s.status === "failed";
        const dot = (/** @type {any} */ v, /** @type {string} */ l) => `${v ? "●" : "○"} ${l}`;
        say({ t: s.t, side: "r", who: WORLD.safe, key: "w:safe", ref: itemRef("safeOutputs", s), label: `safe output ${s.type || "output"}: ${s.status || "no result recorded"}`,
          head: "📬 safe outputs", body: [ok ? "✅" : failed ? bad("✗") : "…", ` ${s.type || "output"}${s.staged ? " (staged)" : ""}`], meta: "",
          info: E("span", null, `${dot(s.request, "requested")} → ${dot(s.execution, "executed")} → ${ok ? "● applied" : failed ? "✗ failed" : "○ result"}`) });
      }
      for (const c of its("compactions")) {
        const pre = n(c.pre), post = n(c.post);
        say({ t: c.t, sid: c.session, side: "r", who: WORLD.squeeze, key: "w:squeeze", ref: itemRef("compactions", c), label: `compaction in ${ctx.sessionLabel(c.session)}: ${fmt.tok(pre)} to ${fmt.tok(post)}`,
          head: "🗜️ compaction", body: `squeezed context ${fmt.tok(pre)} → ${fmt.tok(post)}`, meta: c.trigger || "",
          info: pre != null && post != null ? [bars(chatBar([{ v: pre, fill: WARN }], pre), chatBar([{ v: post, fill: OK }], pre)), E("span", null, `−${fmt.pct(1 - post / Math.max(1, pre))}`)] : null });
      }
      for (const r of its("retries")) {
        say({ t: r.t, sid: r.session, side: "r", who: WORLD.retry, key: "w:retry", ref: itemRef("retries", r), label: `${r.kind || "retry"}: ${r.label || ""} in ${ctx.sessionLabel(r.session)}`,
          head: "🔁 retry", sub: r.kind || "", body: r.label || r.kind || "retry", meta: "", info: null });
      }
      for (const r of its("resets")) {
        const who = cast.of(r.session);
        say({ t: r.t, sid: r.session, side: "c", ref: itemRef("resets", r), color: who.color, label: `conversation reset in ${who.name}`, body: `🧽 ${who.emoji} ${who.name} started a fresh conversation` });
      }
      // lifetimes: joins, finishes and phases (inside the range and the isolated branch)
      const [a, b] = ctx.range, inR = (/** @type {number} */ t) => t != null && t >= a && t <= b;
      const scope = ctx.state.session ? descOf(ctx, ctx.state.session) : null;
      const runCost = sum(ctx.struct.cost || [], (/** @type {any} */ k) => k.derived?.value);
      for (const s of ctx.struct.sessions || []) {
        if (scope && !scope.has(s.id)) continue;
        if (s.kind === "phase" && inR(s.start)) say({ t: s.start, side: "c", ref: ref("session", s.id), color: "#999999", label: `${s.label} phase starts at ${fmt.clock(s.start)}`, body: `🎬 ${s.label} phase` });
        if (s.kind !== "agent" && s.kind !== "subagent") continue;
        const who = cast.of(s.id);
        if (inR(s.start)) say({ t: s.start, fork: s.id, side: "c", ref: ref("session", s.id), color: who.color, label: sessionTitle(s),
          body: [`${who.emoji} `, E("b", null, who.name), " joined the chat", s.model ? [" ", E("small", { class: "mono" }, s.model)] : null] });
        if (!s.open && inR(s.end) && s.end > s.start) {
          const ex = n(s.cost?.exclusive?.value);
          say({ t: s.end, merge: s.id, side: "c", ref: ref("session", s.id), color: who.color, label: sessionTitle(s),
            body: [`👋 ${who.emoji} ${who.name} done in ${fmt.ms(s.end - s.start)}${ex != null ? ` · ${fmt.aic(ex)}` : ""}`, ex != null && runCost ? chatBar([{ v: ex, fill: who.color }], runCost, 70, 8) : null] });
        }
      }
      // say each hand-off once: the fork chip replaces the successful task call that started the subagent
      const forks = new Set(rows.filter(r => r.fork).map(r => r.fork));
      for (let i = rows.length - 1; i >= 0; i--) if (rows[i].delegate && forks.has(rows[i].delegate)) rows.splice(i, 1);
      // chips sort before bubbles at the same instant (a join precedes the new agent's first message)
      rows.sort((p, q) => p.t - q.t || (p.side === "c" ? 0 : 1) - (q.side === "c" ? 0 : 1));
      return rows;
    },
    render(/** @type {HTMLElement} */ el, /** @type {any} */ data, /** @type {any} */ ctx) {
      chatCss(el);
      const rows = this.feed(data, ctx), cast = chatCast(ctx), now = ctx.state.t;
      const gap = Math.max(30e3, (ctx.range[1] - ctx.range[0]) / 40);
      const scope = ctx.state.session ? descOf(ctx, ctx.state.session) : null;
      const shown = cast.agents.filter(a => !scope || scope.has(a.id));
      const graph = chatLanes(shown, cast, ctx.range[0]);
      const out = /** @type {VNode[]} */ ([]);
      let prev = /** @type {any} */ (null), next = false, lastL = "", lastMin = -1;
      const at = (/** @type {number} */ t) => { const fut = t > now, cls = fut ? (next ? " uasx-future" : " uasx-future uasx-next") : ""; if (fut) next = true; return cls; };
      const typing = E("span", { class: "uasx-chat-typing", "aria-hidden": "true" }, E("i", null), E("i", null), E("i", null));
      // Semantic zoom: past a budget of drawn marks, keep an evenly spaced sample of infographics so long runs stay fast.
      const cost = rows.reduce((t, r) => t + marks(r.info), 0), keep = Math.min(1, 2000 / Math.max(1, cost));
      let kept = 0, seen = 0;
      for (const r of rows) {
        if (r.info && keep < 1) { seen++; if (Math.floor(seen * keep) > kept) kept++; else r.info = null; }
        if (prev && r.t - prev.t > gap) {
          out.push(E("div", { class: "uasx-chat-row", "data-side": "c", "data-at": r1(r.t) }, E("div", { class: "uasx-chat-chip gap" }, `⏳ ${fmt.ms(r.t - prev.t)} later`), graph.spine({ t: r.t, side: "c" }, true)));
          prev = null;
        }
        const label = `${fmt.clock(r.t)} ${r.label}`;
        const tag = r.ref ? { "data-ref": r.ref, tabindex: "-1", role: "button", "aria-label": label } : { "aria-label": label };
        if (r.side === "c") {
          out.push(E("div", { class: `uasx-chat-row${at(r.t)}`, "data-side": "c", "data-at": r1(r.t) },
            E("div", { class: `uasx-chat-chip${r.fork || r.merge || r.sid ? " lane" : ""}`, style: `--c:${r.color}`, ...tag }, r.body, typing), graph.spine(r)));
          prev = null;
          continue;
        }
        const cont = prev && prev.side === r.side && prev.key === r.key;
        // identity and time are shown only when they change: same speaker on its side keeps quiet, clocks tick per minute
        const same = r.side === "l" && lastL === r.key, clock = Math.floor(r.t / 60e3) !== lastMin;
        if (r.side === "l") lastL = r.key;
        if (clock) lastMin = Math.floor(r.t / 60e3);
        out.push(E("div", { class: `uasx-chat-row${cont ? " cont" : same ? " same" : ""}${at(r.t)}`, "data-side": r.side, "data-at": r1(r.t), style: `--c:${r.who.color}` },
          E("div", { class: "uasx-chat-msg" },
            r.side === "l" ? E("span", { class: "uasx-chat-av", "aria-hidden": "true" }, r.who.emoji) : null,
            E("div", { class: "uasx-chat-bubble", ...tag },
              same && !r.sub ? null : E("div", { class: "uasx-chat-who" }, r.head, r.sub ? E("small", null, r.sub) : null),
              E("div", null, r.body, typing),
              r.meta ? E("div", { class: "uasx-chat-meta" }, r.meta) : null)),
          graph.spine(r),
          E("div", { class: "uasx-chat-info", "aria-hidden": "true" }, clock ? E("time", null, fmt.clock(r.t)) : null, r.info)));
        prev = r;
      }
      const cut = ["calls", "tools", "words", "security", "blocked", "safe", "compactions", "resets", "retries"].filter(k => data?.[k]?.truncated);
      const tree = [
        E("div", { class: "uasx-chat-cast", "aria-label": "Cast" }, shown.map(a =>
          E("span", { "data-ref": ref("session", a.id), tabindex: "-1", role: "button", style: `--c:${a.color}`, "aria-label": sessionTitle(a.s) },
            E("span", { class: "uasx-chat-av", "aria-hidden": "true" }, a.emoji), a.name, a.s.model ? [" ", E("small", null, a.s.model)] : null))),
        keep < 1 ? note(`Infographics shown for about ${Math.round(keep * 100)}% of messages; brush a shorter range to see every chart.`) : null,
        cut.length ? note(`Showing the most significant ${cut.join(", ")} in range; brush a shorter range in another view to read every message.`) : null,
        rows.length
          ? E("div", { class: `uasx-chat${ctx.width < 640 ? " narrow" : ""}`, style: `--spine:${graph.px}px`, role: "list", "aria-label": `Trace as a chat, ${rows.length} messages` }, out)
          : note("Nothing was said in this range."),
        note("Agents speak left, prompts, tools and controls answer right; each agent runs on its own coloured lane, forking when it joins and merging when it is done. Opposite each bubble: context gauge, token stack (",
          E("span", { style: `color:${OK}` }, "cached"), " · ", E("span", { style: "color:var(--uas-sel)" }, "new"), " · ", E("span", { style: `color:${WARN}` }, "out"),
          "), and argument / result size bars. Message text is never shown."),
      ];
      fill(el, tree);
    },
    describe(/** @type {any} */ data, /** @type {any} */ ctx) {
      const rows = this.feed(data, ctx);
      if (!rows.length) return "No messages in range.";
      const talk = new Map();
      for (const r of rows) if (r.side === "l") talk.set(r.who.name, (talk.get(r.who.name) || 0) + 1);
      const top = [...talk].sort((a, b) => b[1] - a[1])[0];
      const big = biggest(data?.tools?.items || [], (/** @type {any} */ x) => x.result?.chars);
      return `${rows.length} messages: ${rows.filter(r => r.side === "l").length} from ${talk.size} agent(s), ${rows.filter(r => r.side === "r").length} from prompts, tools and controls.${top ? ` ${top[0]} spoke most (${top[1]}).` : ""}${big?.result?.chars != null ? ` Loudest reply: ${big.name} with ${fmt.chars(big.result.chars)}.` : ""}`;
    },
  });

  // ---------- registration ----------
  const VIEWS = [timeline, chat, branches, models, context, mcp, economics, security];
  /** Registers every built-in track and view with the explorer registry (idempotent). */
  function registerAll() {
    for (const m of [...TRACKS, ...VIEWS]) if (!X.getModule(m.id, m.kind)) X.register(m);
  }
  registerAll();
  return { TRACKS, VIEWS, track, view, registerAll, helpers: { barList, stack, tiles, item, glyphAt, missingAt, svgEl, axis, binBars } };
});
