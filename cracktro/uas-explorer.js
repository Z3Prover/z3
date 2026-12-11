/* Cracktro UAS explorer: a modular, story-driven explorer for Unified Agent Session recordings.
 *
 * Layers (each usable on its own; only the last two touch the DOM):
 *   registry    visualization modules (timeline tracks and views) declare the UAS categories and telemetry fields they
 *               understand, their representations, interactions, zoom behaviour, missing-telemetry policy and
 *               lifecycle; the explorer composes whatever is registered (engine/uas-modules.js holds the built-ins).
 *   state       one serializable navigation state per explorer (mode, session, selection, filters, tracks, range,
 *               time, speed, layout, ...), patch/normalize helpers and a compact deep-link encoding (`&uas=`).
 *   engines     adapters over the replay: simEngine() wraps a CracktroSim handle whose worker runs engine/uas.js (all
 *               parsing, indexing, aggregation and state reconstruction happen there); localEngine() runs the same
 *               engine in process for tests and tools.
 *   Explorer    the controller: shared state, story steps and return-to-story, a bounded query cache with generation
 *               counters so stale results never render, playback over the single logical clock.
 *   mount()     the DOM explorer: controls, panes (side-by-side), inspector, live summaries, keyboard and deep links.
 *   slide()     a Cracktro slide whose replay worker starts on enter and is closed on leave (CracktroSim.attach).
 * Nothing here re-executes an agent or invents telemetry: views render what engine/uas.js reports, with provenance.
 *
 * Browser: window.CracktroUASExplorer (classic script, after runtime.js, sim.js and uas.js). Node: require() for tests.
 * Guide: uas-explorer.md. Types: CracktroDeck.UASExplorer in runtime.d.ts.
 */
(function (root, factory) {
  const api = factory(root);
  if (typeof module === "object" && module.exports) module.exports = api;
  else root.CracktroUASExplorer = api;
})(typeof globalThis !== "undefined" ? globalThis : this, function (root) {
  "use strict";

  const SELF_URL = (() => { try { return root.document?.currentScript?.src || ""; } catch { return ""; } })();
  const noop = () => {};

  // ---------- helpers ----------
  const esc = (/** @type {any} */ s) => String(s ?? "").replace(/[&<>"']/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[c] || c);
  // ---------- DOM building ----------
  // Rendering never parses markup: modules describe nodes with E (HTML) and S (SVG), and build()/fill() create them
  // with createElement/createElementNS/createTextNode. Strings are always text, so no content needs escaping.
  const SVG_NS = "http://www.w3.org/2000/svg";
  /** @typedef {{ tag: string, attrs: Record<string, any>, kids: any[], ns?: string }} VNode */
  /** An HTML element node; null/false/"" children are skipped and nested arrays are flattened. @returns {VNode} */
  const E = (/** @type {string} */ tag, /** @type {Record<string, any> | null} */ attrs = null, /** @type {any[]} */ ...kids) =>
    ({ tag, attrs: attrs || {}, kids: kids.flat(Infinity).filter(k => k != null && k !== false && k !== "") });
  /** An SVG element node. @returns {VNode} */
  const S = (/** @type {string} */ tag, /** @type {Record<string, any> | null} */ attrs = null, /** @type {any[]} */ ...kids) => ({ ...E(tag, attrs, ...kids), ns: SVG_NS });
  /** Creates real DOM nodes: an array becomes a fragment, a string a text node; null/false attributes are omitted, true is empty. */
  function build(/** @type {Document} */ doc, /** @type {any} */ v) {
    if (Array.isArray(v)) { const f = doc.createDocumentFragment(); for (const k of v.flat(Infinity)) if (k != null && k !== false && k !== "") f.appendChild(build(doc, k)); return f; }
    if (typeof v !== "object" || v === null) return doc.createTextNode(String(v ?? ""));
    const node = v.ns ? doc.createElementNS(v.ns, v.tag) : doc.createElement(v.tag);
    for (const [k, val] of Object.entries(v.attrs)) if (val != null && val !== false) node.setAttribute(k, val === true ? "" : String(val));
    for (const k of v.kids) node.appendChild(build(doc, k));
    return node;
  }
  /** Replaces the children of `el` with the nodes built from `tree` (clearing is the only innerHTML write). */
  function fill(/** @type {any} */ el, /** @type {any} */ tree) {
    el.innerHTML = "";
    el.appendChild(build(el.ownerDocument, tree));
    return el;
  }
  /** Counts drawn marks in a node tree (the tags the render budget counts). */
  const marks = (/** @type {any} */ v) => (v && typeof v === "object" ? (Array.isArray(v) ? v.reduce((t, k) => t + marks(k), 0) : (/^(rect|path|circle|line|text|g|li)$/.test(v.tag) ? 1 : 0) + marks(v.kids)) : 0);
  const dom = { SVG_NS, E, S, build, fill, marks };

  const clamp = (/** @type {number} */ v, /** @type {number} */ a, /** @type {number} */ b) => Math.max(a, Math.min(b, v));
  const round = (/** @type {number} */ v, d = 1) => Math.round(v * 10 ** d) / 10 ** d;
  const short = (/** @type {number} */ v) => {
    const a = Math.abs(v);
    return a >= 1e9 ? `${round(v / 1e9)}B` : a >= 1e6 ? `${round(v / 1e6, a >= 1e7 ? 0 : 1)}M` : a >= 1e3 ? `${round(v / 1e3, a >= 1e4 ? 0 : 1)}k` : String(round(v));
  };
  /** Formatters keep units explicit: tokens, characters and bytes are never interchangeable. */
  const fmt = {
    n: (/** @type {any} */ v) => (v == null || !Number.isFinite(v) ? "—" : short(v)),
    tok: (/** @type {any} */ v) => (v == null ? "unavailable" : `${short(v)} tok`),
    chars: (/** @type {any} */ v) => (v == null ? "unavailable" : `${short(v)} chars`),
    bytes: (/** @type {any} */ v) => (v == null ? "unavailable" : `${short(v)} B`),
    aic: (/** @type {any} */ v) => (v == null ? "unavailable" : `${v < 0.01 && v > 0 ? v.toFixed(4) : v < 10 ? v.toFixed(2) : v.toFixed(1)} AIC`),
    pct: (/** @type {any} */ v) => (v == null || !Number.isFinite(v) ? "—" : `${round(v * 100, v < 0.1 ? 1 : 0)}%`),
    ms(/** @type {any} */ v) {
      if (v == null || !Number.isFinite(v)) return "—";
      if (v < 1000) return `${Math.round(v)} ms`;
      if (v < 60e3) return `${round(v / 1000)} s`;
      if (v < 3600e3) return `${Math.floor(v / 60e3)}m ${String(Math.floor((v % 60e3) / 1000)).padStart(2, "0")}s`;
      return `${round(v / 3600e3)} h`;
    },
    clock(/** @type {number} */ v) {
      const s = Math.max(0, Math.floor((v || 0) / 1000));
      const hh = Math.floor(s / 3600), mm = Math.floor((s % 3600) / 60), ss = s % 60;
      return `${hh ? `${hh}:${String(mm).padStart(2, "0")}` : mm}:${String(ss).padStart(2, "0")}`;
    },
  };
  /** Okabe-Ito: distinguishable under the common colour-vision deficiencies; every encoding also has a glyph or shape. */
  const PALETTE = ["#56B4E9", "#E69F00", "#009E73", "#CC79A7", "#B392F0", "#0072B2", "#D55E00", "#999999"];
  const SHAPES = ["circle", "diamond", "square", "triangle", "star", "cross"];
  /** SVG path data centred on 0,0 with radius r. */
  function shape(/** @type {string} */ kind, r = 5) {
    switch (kind) {
      case "diamond": return `M0,${-r}L${r},0L0,${r}L${-r},0Z`;
      case "square": return `M${-r * 0.85},${-r * 0.85}h${r * 1.7}v${r * 1.7}h${-r * 1.7}Z`;
      case "triangle": return `M0,${-r}L${r},${r * 0.8}L${-r},${r * 0.8}Z`;
      case "cross": return `M${-r},${-r}L${r},${r}M${r},${-r}L${-r},${r}`;
      case "star": return Array.from({ length: 10 }, (_, k) => { const a = (Math.PI / 5) * k - Math.PI / 2, q = k % 2 ? r * 0.45 : r; return `${k ? "L" : "M"}${round(Math.cos(a) * q, 2)},${round(Math.sin(a) * q, 2)}`; }).join("") + "Z";
      case "bar": return `M-1.5,${-r}h3v${2 * r}h-3Z`;
      default: return `M${-r},0a${r},${r} 0 1,0 ${2 * r},0a${r},${r} 0 1,0 ${-2 * r},0`;
    }
  }
  /** Linear scale from a domain to a range. */
  const scale = (/** @type {number[]} */ [d0, d1], /** @type {number[]} */ [r0, r1]) => {
    const k = d1 === d0 ? 0 : (r1 - r0) / (d1 - d0);
    return (/** @type {number} */ v) => r0 + (v - d0) * k;
  };
  /** Greedy interval packing into rows (concurrency lanes); returns the row per item and the row count. */
  function packRows(/** @type {{ a: number, b: number }[]} */ xs, maxRows = 8) {
    const ends = /** @type {number[]} */ ([]);
    const rows = xs.map(x => {
      let r = ends.findIndex(e => e <= x.a);
      if (r < 0) { r = ends.length < maxRows ? ends.length : ends.indexOf(Math.min(...ends)); }
      ends[r] = Math.max(ends[r] ?? -Infinity, x.b);
      return r;
    });
    return { rows, count: Math.max(1, ends.length) };
  }
  /** Squarified treemap. items: [{ value, ... }]; returns the items with x, y, w, h (values <= 0 are dropped). */
  function treemap(/** @type {any[]} */ items, x = 0, y = 0, w = 100, h = 100) {
    let rest = items.filter(v => v.value > 0).sort((a, b) => b.value - a.value);
    const total = rest.reduce((a, v) => a + v.value, 0);
    if (!total || w <= 0 || h <= 0) return [];
    const k = (w * h) / total;
    const out = [];
    const worst = (/** @type {any[]} */ row, /** @type {number} */ side) => {
      const s = row.reduce((a, v) => a + v.value * k, 0);
      const mx = Math.max(...row.map(v => v.value * k)), mn = Math.min(...row.map(v => v.value * k));
      return Math.max((side * side * mx) / (s * s), (s * s) / (side * side * mn));
    };
    while (rest.length) {
      const side = Math.min(w, h);
      let row = [rest[0]], best = worst(row, side);
      for (let i = 1; i < rest.length; i++) {
        const next = worst([...row, rest[i]], side);
        if (next > best) break;
        row.push(rest[i]); best = next;
      }
      const thick = row.reduce((a, v) => a + v.value * k, 0) / side;
      let off = 0;
      for (const it of row) {
        const len = (it.value * k) / thick;
        out.push(w >= h ? { ...it, x, y: y + off, w: thick, h: len } : { ...it, x: x + off, y, w: len, h: thick });
        off += len;
      }
      if (w >= h) { x += thick; w -= thick; } else { y += thick; h -= thick; }
      rest = rest.slice(row.length);
    }
    return out;
  }

  // ---------- references ----------
  /** A selection reference is a string "kind:id" (serializable, deep-linkable): call:12, tool:3, session:r0/agent/main. */
  const REF_KINDS = ["call", "tool", "rpc", "network", "security", "safeOutput", "compaction", "session", "event"];
  const ref = (/** @type {string} */ kind, /** @type {any} */ id) => `${kind}:${id}`;
  function parseRef(/** @type {any} */ s) {
    if (!s || typeof s !== "string") return null;
    const k = s.indexOf(":");
    if (k < 0) return null;
    const kind = s.slice(0, k), id = s.slice(k + 1);
    if (!REF_KINDS.includes(kind) || !id) return null;
    if (kind === "session") return { kind, id };
    const n = Number(id);
    return Number.isInteger(n) && n >= 0 ? { kind, id: n } : null;
  }
  /** The engine's inspect() argument for a reference. */
  const inspectArg = (/** @type {any} */ r) => (r ? { [r.kind]: r.id } : null);
  /** Which reference a query collection item produces. */
  const COLLECTION_REF = { calls: "call", tools: "tool", rpc: "rpc", network: "network", security: "security", safeOutputs: "safeOutput", compactions: "compaction", sessions: "session", transitions: "call", events: "event", retries: "event", routing: "event", context: "call", observations: "call", resets: "call" };
  function itemRef(/** @type {string} */ from, /** @type {any} */ x) {
    const kind = /** @type {Record<string,string>} */ (COLLECTION_REF)[from];
    if (!kind || !x) return "";
    if (kind === "session") return ref(kind, x.id);
    if (from === "transitions" || from === "context" || from === "observations" || from === "resets") return x.call != null ? ref("call", x.call) : "";
    if (kind === "event") return x.i != null ? ref("event", x.i) : "";
    return x.index != null ? ref(kind, x.index) : x.i != null ? ref("event", x.i) : "";
  }

  // ---------- module registry ----------
  /** @type {Map<string, any>} */
  const registry = new Map();
  const REQUIRED = ["id", "kind", "label", "categories", "fields", "representations", "interactions", "zoom", "missing", "lifecycle"];
  /** Returns the list of problems with a module declaration (empty when valid). */
  function validate(/** @type {any} */ m) {
    const errs = [];
    if (!m || typeof m !== "object") return ["module must be an object"];
    for (const k of REQUIRED) if (m[k] == null) errs.push(`missing ${k}`);
    if (m.id != null && !/^[a-z][\w-]*$/i.test(String(m.id))) errs.push("id must be a word (letters, digits, - or _)");
    if (m.kind != null && m.kind !== "track" && m.kind !== "view") errs.push('kind must be "track" or "view"');
    for (const k of ["categories", "fields", "representations", "interactions"]) if (m[k] != null && (!Array.isArray(m[k]) || !m[k].length)) errs.push(`${k} must be a non-empty array`);
    if (m.zoom != null && typeof m.zoom !== "object") errs.push("zoom must describe the behaviour per zoom level");
    if (typeof m.render !== "function") errs.push("render() is required");
    if (typeof m.describe !== "function") errs.push("describe() is required (screen-reader summary)");
    if (m.query != null && typeof m.query !== "function") errs.push("query(ctx) must be a function returning named queries");
    if (m.available != null && typeof m.available !== "function") errs.push("available(structure) must be a function");
    if (m.dispose != null && typeof m.dispose !== "function") errs.push("dispose() must be a function");
    return errs;
  }
  // Tracks and views have separate id namespaces, so a "context" track and a "context" view can coexist.
  const rkey = (/** @type {string} */ kind, /** @type {string} */ id) => `${kind}:${id}`;
  /** Registers (or replaces) a module. Throws with every problem when the declaration is invalid. */
  function register(/** @type {any} */ m) {
    const errs = validate(m);
    if (errs.length) throw new Error(`CracktroUASExplorer.register(${m?.id ?? "?"}): ${errs.join("; ")}`);
    const k = rkey(m.kind, m.id);
    registry.set(k, Object.freeze({ order: registry.get(k)?.order ?? registry.size, ...m }));
    return m.id;
  }
  /** Removes a module; without `kind`, removes both the track and the view with this id. */
  const unregister = (/** @type {string} */ id, /** @type {"track"|"view"|undefined} */ kind) => (kind ? registry.delete(rkey(kind, id)) : [registry.delete(rkey("track", id)), registry.delete(rkey("view", id))].some(Boolean));
  /** Looks up a module by id (and kind); without `kind`, a view wins over a track with the same id. */
  const getModule = (/** @type {string} */ id, /** @type {"track"|"view"|undefined} */ kind) => (kind ? registry.get(rkey(kind, id)) : registry.get(rkey("view", id)) || registry.get(rkey("track", id))) || null;
  const modules = (/** @type {"track"|"view"|undefined} */ kind) => [...registry.values()].filter(m => !kind || m.kind === kind).sort((a, b) => a.order - b.order);

  // ---------- semantic zoom ----------
  /** Named zoom levels by visible span; each track decides what to show at each (see module `zoom`). */
  const ZOOM = [
    { id: "run", min: 15 * 60e3, label: "Run", reveal: "phases, agent lifetimes, delegation, activity density, cumulative cost" },
    { id: "phase", min: 2 * 60e3, label: "Phase", reveal: "turns, call and tool density, context transitions, interventions" },
    { id: "turn", min: 10e3, label: "Turn", reveal: "individual inference calls, tool calls, payload sizes, routing" },
    { id: "event", min: 0, label: "Event", reveal: "individual UAS events, network operations, RPC messages" },
  ];
  const zoomLevel = (/** @type {number} */ spanMs) => ZOOM.find(z => spanMs >= z.min) || ZOOM[ZOOM.length - 1];
  /** True when a query result is small enough to draw as individual observations. */
  const detailed = (/** @type {any} */ res, /** @type {any} */ ctx) => !!res && !res.truncated && (res.total || 0) <= ctx.budget;

  // ---------- navigation state ----------
  const LAYOUTS = ["git", "swimlane", "tree", "spacetime", "flame"];
  const STATE_KEYS = ["mode", "split", "session", "compare", "sel", "filter", "tracks", "range", "t", "speed", "layout", "collapsed", "highlight", "dims"];
  function defaults() {
    return { mode: "timeline", split: "", session: "", compare: /** @type {string[]} */ ([]), sel: "", filter: { text: "", cat: "", model: "", tool: "" }, tracks: composeTracks(null, null), range: /** @type {number[]|null} */ (null), t: 0, speed: 16, layout: "git", collapsed: /** @type {string[]} */ ([]), highlight: /** @type {string[]} */ ([]), dims: /** @type {string[]} */ ([]) };
  }
  /**
   * Track configuration from a spec. A spec lists tracks in display order: ids or { id, on, weight, expanded }.
   * Listed tracks come first (on unless `on: false`); every other registered track follows, off. null keeps `prev`.
   */
  function composeTracks(/** @type {any[]|null} */ spec, /** @type {any[]|null} */ prev) {
    const all = modules("track");
    const base = new Map((prev || []).map(x => [x.id, x]));
    if (!spec) {
      if (prev) {
        const out = prev.filter(x => !!getModule(x.id, "track"));
        for (const m of all) if (!out.some(x => x.id === m.id)) out.push({ id: m.id, on: false, weight: 1, expanded: false });
        return out;
      }
      return all.map(m => ({ id: m.id, on: !!m.defaultOn, weight: m.weight || 1, expanded: false }));
    }
    const out = [];
    for (const raw of spec) {
      const x = typeof raw === "string" ? { id: raw } : raw;
      if (!x || !getModule(x.id, "track") || out.some(o => o.id === x.id)) continue;
      const b = base.get(x.id);
      out.push({ id: x.id, on: x.on ?? true, weight: x.weight ?? b?.weight ?? getModule(x.id, "track").weight ?? 1, expanded: x.expanded ?? b?.expanded ?? false });
    }
    for (const m of all) if (!out.some(x => x.id === m.id)) out.push({ id: m.id, on: false, weight: base.get(m.id)?.weight ?? m.weight ?? 1, expanded: base.get(m.id)?.expanded ?? false });
    return out;
  }
  /** Applies a patch; `null` resets a key to its default. Filters merge; tracks compose. */
  function applyPatch(/** @type {any} */ state, /** @type {any} */ patch = {}) {
    const d = defaults();
    const next = { ...state };
    for (const k of STATE_KEYS) {
      if (!(k in patch)) continue;
      const v = patch[k];
      if (v === null || v === undefined) next[k] = /** @type {any} */ (d)[k];
      else if (k === "filter") next.filter = { ...state.filter, ...v };
      else if (k === "tracks") next.tracks = composeTracks(v, state.tracks);
      else next[k] = Array.isArray(v) ? [...v] : v;
    }
    return next;
  }
  /** Clamps and repairs a state (unknown modes, inverted ranges, ...). With a structure, also checks sessions. */
  function normalize(/** @type {any} */ s, /** @type {any} */ struct = null) {
    const d = defaults();
    const out = { ...d, ...s };
    const view = (/** @type {string} */ id) => !!getModule(id, "view");
    if (!view(out.mode)) out.mode = view(d.mode) ? d.mode : modules("view")[0]?.id || d.mode;
    if (out.split && (!view(out.split) || out.split === out.mode)) out.split = "";
    out.filter = { ...d.filter, ...(s.filter || {}) };
    for (const k of Object.keys(out.filter)) out.filter[k] = String(out.filter[k] ?? "");
    out.tracks = composeTracks(null, Array.isArray(s.tracks) ? s.tracks.map((/** @type {any} */ x) => ({ id: x.id, on: !!x.on, weight: clamp(Number(x.weight) || 1, 0.5, 4), expanded: !!x.expanded })) : d.tracks);
    const dur = struct?.duration ?? Infinity;
    if (!Array.isArray(out.range) || out.range.length !== 2 || !(out.range[1] > out.range[0])) out.range = null;
    else out.range = [Math.max(0, out.range[0]), Math.min(dur, out.range[1])];
    if (out.range && !(out.range[1] > out.range[0])) out.range = null;
    out.t = clamp(Number(out.t) || 0, 0, dur);
    out.speed = Number(out.speed) > 0 ? Number(out.speed) : d.speed;
    if (!LAYOUTS.includes(out.layout)) out.layout = d.layout;
    for (const k of ["compare", "collapsed", "highlight", "dims"]) out[k] = Array.isArray(out[k]) ? [...new Set(out[k].map(String).filter(Boolean))] : [];
    if (typeof out.session !== "string") out.session = "";
    if (typeof out.sel !== "string" || (out.sel && !parseRef(out.sel))) out.sel = "";
    if (struct?.sessions) {
      const ids = new Set(struct.sessions.map((/** @type {any} */ x) => x.id));
      if (out.session && !ids.has(out.session)) out.session = "";
      out.compare = out.compare.filter((/** @type {string} */ x) => ids.has(x));
      out.collapsed = out.collapsed.filter((/** @type {string} */ x) => ids.has(x));
    }
    return out;
  }

  // ---------- deep links ----------
  // Compact, readable and fragment-safe: key:value pairs joined by ';', lists by ','. Only non-default keys appear.
  const KEYS = { mode: "m", split: "v", session: "s", compare: "c", sel: "e", range: "r", t: "t", speed: "x", layout: "l", collapsed: "z", highlight: "h", dims: "d" };
  const FILTER_KEYS = { text: "q", cat: "k", model: "o", tool: "u" };
  const encPart = (/** @type {any} */ v) => encodeURI(String(v)).replace(/[;:,&#=+!*]/g, c => `%${c.charCodeAt(0).toString(16).toUpperCase().padStart(2, "0")}`);
  const decPart = (/** @type {string} */ v) => { try { return decodeURIComponent(v); } catch { return ""; } };
  /** Serializes a state (plus optional story position) to the `uas=` deep-link value. */
  function encodeState(/** @type {any} */ state, /** @type {{ story?: number, dirty?: boolean }} */ extra = {}) {
    const d = defaults(), s = normalize(state);
    const out = [];
    for (const [k, key] of Object.entries(KEYS)) {
      const v = s[k], dv = /** @type {any} */ (d)[k];
      if (JSON.stringify(v) === JSON.stringify(dv)) continue;
      if (k === "range") out.push(`${key}:${Math.round(v[0])},${Math.round(v[1])}`);
      else if (k === "t") out.push(`${key}:${Math.round(v)}`);
      else if (Array.isArray(v)) out.push(`${key}:${v.map(encPart).join(",")}`);
      else out.push(`${key}:${encPart(v)}`);
    }
    for (const [k, key] of Object.entries(FILTER_KEYS)) if (s.filter[k]) out.push(`${key}:${encPart(s.filter[k])}`);
    if (JSON.stringify(s.tracks) !== JSON.stringify(d.tracks)) {
      out.push(`k~:${s.tracks.map((/** @type {any} */ x) => `${x.on ? "" : "!"}${encPart(x.id)}${x.weight !== 1 ? `*${x.weight}` : ""}${x.expanded ? "+" : ""}`).join(",")}`);
    }
    if (extra.story != null && extra.story >= 0) out.push(`st:${extra.story}`);
    if (extra.dirty) out.push("u:1");
    return out.join(";");
  }
  /** Parses a `uas=` value into { patch, story, dirty }. Unknown keys and malformed values are ignored. */
  function decodeState(/** @type {string} */ str) {
    const patch = /** @type {any} */ ({}), filter = /** @type {any} */ ({});
    let story = -1, dirty = false;
    const byKey = Object.fromEntries(Object.entries(KEYS).map(([k, v]) => [v, k]));
    const byFilter = Object.fromEntries(Object.entries(FILTER_KEYS).map(([k, v]) => [v, k]));
    for (const pair of String(str || "").split(";")) {
      const at = pair.indexOf(":");
      if (at < 1) continue;
      const key = pair.slice(0, at), raw = pair.slice(at + 1);
      if (key === "st") { const n = Number(raw); if (Number.isInteger(n) && n >= 0) story = n; continue; }
      if (key === "u") { dirty = raw === "1"; continue; }
      if (key === "k~") {
        patch.tracks = raw.split(",").filter(Boolean).map(tok => {
          const m = /^(!?)([^*+]+)(?:\*([\d.]+))?(\+?)$/.exec(tok);
          return m ? { id: decPart(m[2]), on: !m[1], weight: m[3] ? Number(m[3]) : 1, expanded: !!m[4] } : null;
        }).filter(Boolean);
        continue;
      }
      if (byFilter[key]) { filter[byFilter[key]] = decPart(raw); continue; }
      const k = byKey[key];
      if (!k) continue;
      if (k === "range") { const [a, b] = raw.split(",").map(Number); if (Number.isFinite(a) && Number.isFinite(b) && b > a) patch.range = [a, b]; }
      else if (k === "t" || k === "speed") { const n = Number(raw); if (Number.isFinite(n) && n >= 0) patch[k] = n; }
      else if (["compare", "collapsed", "highlight", "dims"].includes(k)) patch[k] = raw.split(",").filter(Boolean).map(decPart);
      else patch[k] = decPart(raw);
    }
    if (Object.keys(filter).length) patch.filter = filter;
    return { patch, story, dirty };
  }
  /** Reads and writes `&uas=` inside a Cracktro hash (#slide-id&view&uas=...). */
  const hashParam = {
    get(/** @type {string} */ hash) { const m = /[#&]uas=([^&]*)/.exec(hash || ""); return m ? m[1] : null; },
    set(/** @type {string} */ hash, /** @type {string|null} */ value) {
      const base = String(hash || "").replace(/&uas=[^&]*/g, "");
      return value ? `${base || "#"}&uas=${value}` : base;
    },
  };

  // ---------- stories ----------
  /** The state patch of a story step (symbolic session/select/time are resolved by resolveStory). */
  function stepPatch(/** @type {any} */ step) {
    const p = /** @type {any} */ ({});
    for (const k of ["mode", "split", "compare", "tracks", "filter", "highlight", "range", "speed", "layout", "dims"]) if (k in step) p[k] = step[k];
    if ("collapse" in step) p.collapsed = step.collapse;
    if (typeof step.time === "number") p.t = step.time;
    if (typeof step.session === "string" || step.session === null) p.session = step.session || "";
    if (typeof step.select === "string" || step.select === null) p.sel = step.select || "";
    return p;
  }
  /** Finds a session by id, { id }, { label } or { label, kind }. */
  function findSession(/** @type {any} */ struct, /** @type {any} */ q) {
    if (!q || !struct) return null;
    if (typeof q === "string") return struct.sessions.find((/** @type {any} */ s) => s.id === q) || null;
    return struct.sessions.find((/** @type {any} */ s) => (q.id == null || s.id === q.id) && (q.label == null || s.label === q.label) && (q.kind == null || s.kind === q.kind) && (q.rec == null || s.rec === q.rec)) || null;
  }
  /**
   * Resolves a story into full explorer states, one per step. Steps fold cumulatively onto `initial`. Symbolic values
   * resolve against the recording: `session: { label }`, `compare: [{ label }]`, `select: { from, where, sort, desc }`
   * (the first match becomes the selection and, unless `time` is given, the playback position), `time: "end"|"select"`.
   * @param {any} initial @param {any[]} steps @param {{ struct?: any, query?: (q: any) => Promise<any> }} [env]
   */
  async function resolveStory(initial, steps, env = {}) {
    const struct = env.struct || null;
    let cur = normalize(applyPatch(defaults(), initial || {}), struct);
    const out = [];
    for (const step of steps || []) {
      cur = applyPatch(cur, stepPatch(step));
      if (step.session && typeof step.session === "object") cur.session = findSession(struct, step.session)?.id || "";
      if (Array.isArray(step.compare)) cur.compare = step.compare.map((/** @type {any} */ c) => (typeof c === "string" ? c : findSession(struct, c)?.id)).filter(Boolean);
      if (Array.isArray(step.collapse)) cur.collapsed = step.collapse.map((/** @type {any} */ c) => (typeof c === "string" ? c : findSession(struct, c)?.id)).filter(Boolean);
      let selT = null;
      if (step.select && typeof step.select === "object" && env.query) {
        const q = step.select;
        const where = { ...(q.where || {}) };
        if (where.session && typeof where.session === "object") where.session = findSession(struct, where.session)?.id;
        const res = await env.query({ from: q.from, where, items: { limit: 100000, sort: q.sort || "t", desc: !!q.desc, raw: true } });
        const hit = res?.items?.[q.nth || 0];
        cur.sel = hit ? itemRef(q.from, hit) : "";
        selT = hit ? hit.t ?? hit.start ?? null : null;
      }
      if (step.time === "end" && struct) cur.t = struct.duration;
      else if ((step.time === "select" || (step.time == null && step.select && typeof step.select === "object")) && selT != null) cur.t = selT;
      cur = normalize(cur, struct);
      out.push(cur);
    }
    return out;
  }

  // ---------- engines ----------
  /**
   * In-process engine over engine/uas.js (tests, tools, Node). `clock: "manual"` advances only through tick(ms).
   * @param {any} UAS the CracktroUAS module @param {any} input a built Trace or recordings for UAS.build
   */
  function localEngine(UAS, input, o = /** @type {any} */ ({})) {
    const T = input && input.events && input.sessions ? input : UAS.build(input, o.build || {});
    let t = 0, speed = o.speed || 1, playing = false, closed = false, timer = /** @type {any} */ (null), last = 0;
    const subs = new Set();
    const status = () => (closed ? "DISPOSED" : playing ? "RUNNING" : t >= T.duration ? "COMPLETED" : "PAUSED");
    const emit = () => { if (closed) return; const f = { t, status: status(), duration: T.duration, view: UAS.stateAt(T, t, {}) }; for (const fn of [...subs]) fn(f); };
    const advance = (/** @type {number} */ dt) => {
      t = Math.min(T.duration, t + dt * speed);
      if (t >= T.duration) { playing = false; stop(); }
      emit();
    };
    const stop = () => { if (timer) { clearInterval(timer); timer = null; } };
    const nextEventT = () => { const e = T.events.find((/** @type {any} */ x) => x.t > t); return e ? e.t : T.duration; };
    return {
      kind: "local", trace: T,
      get status() { return status(); },
      get time() { return t; },
      structure: async () => UAS.structure(T),
      query: async (/** @type {any} */ q) => UAS.query(T, q),
      inspect: async (/** @type {any} */ r) => UAS.inspect(T, r),
      stateAt: async (/** @type {number} */ ms) => UAS.stateAt(T, ms, {}),
      async seek(/** @type {number} */ ms) { t = clamp(ms, 0, T.duration); emit(); return t; },
      async step(n = 1) { for (let k = 0; k < n; k++) t = nextEventT(); emit(); return t; },
      async play() {
        if (closed) return;
        if (t >= T.duration) t = 0;
        playing = true;
        if (o.clock !== "manual" && !timer) { last = Date.now(); timer = setInterval(() => { const now = Date.now(); advance(now - last); last = now; }, 50); }
        emit();
      },
      async pause() { playing = false; stop(); emit(); },
      async setSpeed(/** @type {number} */ x) { speed = x > 0 ? x : speed; },
      tick(/** @type {number} */ ms) { if (playing) advance(ms); },
      onFrame(/** @type {(f: any) => void} */ fn) { subs.add(fn); return () => { subs.delete(fn); }; },
      async close() { closed = true; playing = false; stop(); subs.clear(); },
      get closed() { return closed; },
    };
  }
  /**
   * Worker engine over a CracktroSim handle running the engine/uas.js replay model (CracktroUAS.connect or a sim of
   * CracktroSim.attach). Every query, inspection and state reconstruction is an RPC to the worker.
   */
  function simEngine(/** @type {any} */ h) {
    const call = async (/** @type {string} */ name, /** @type {any} */ arg) => {
      const r = await h.commands[name]({ json: JSON.stringify(arg ?? {}) });
      return r && r.json ? JSON.parse(r.json) : null;
    };
    let duration = 0;
    const toFrame = (/** @type {any} */ s) => {
      const st = s.state || {};
      let view = null;
      try { view = st.view ? JSON.parse(st.view) : null; } catch { view = null; }
      if (st.duration) duration = st.duration * 1000;
      return { t: (s.position?.time ?? st.time ?? 0) * 1000, status: s.status, duration, view };
    };
    return {
      kind: "worker", handle: h,
      get status() { return h.status; },
      get time() { return (h.position?.time || 0) * 1000; },
      structure: () => call("Structure"),
      query: (/** @type {any} */ q) => call("Query", q),
      inspect: (/** @type {any} */ r) => call("InspectEvent", r),
      stateAt: (/** @type {number} */ ms) => call("StateAt", { time: ms / 1000 }),
      select: (/** @type {any} */ r) => call("Select", r || {}),
      async seek(/** @type {number} */ ms) { const r = await h.seek({ time: Math.max(0, ms) / 1000 }); return (r?.reached?.time ?? ms / 1000) * 1000; },
      async step(n = 1) {
        if (h.status === "RUNNING") await h.pause();
        if (h.status === "COMPLETED") return;
        await h.step(n);
      },
      async play() {
        if (h.status === "COMPLETED") await h.seek({ time: 0 });
        if (h.status === "READY" || h.status === "PAUSED") await h.start();
      },
      async pause() { if (h.status === "RUNNING") await h.pause(); },
      setSpeed: (/** @type {number} */ x) => h.setSpeed(x),
      onFrame(/** @type {(f: any) => void} */ fn) { return h.onFrame((/** @type {any} */ s) => fn(toFrame(s))); },
      close: () => h.close(),
      get closed() { return !!h.closed; },
    };
  }

  // ---------- controller ----------
  /** Which global filters apply to which collections (filters never silently empty a collection that lacks the field). */
  const FILTER_SCOPE = { model: ["calls", "tools"], tool: ["tools", "rpc"], cat: ["events"] };
  const prefersReducedMotion = () => { try { return !!root.CracktroDeck?.reducedMotion?.() || !!root.matchMedia?.("(prefers-reduced-motion: reduce)").matches; } catch { return false; } };

  class Explorer {
    /** @param {{ engine?: any, initial?: any, story?: { steps: any[] } | any[], cacheSize?: number }} [o] */
    constructor(o = {}) {
      this.engine = /** @type {any} */ (null);
      this.struct = /** @type {any} */ (null);
      this.frame = /** @type {any} */ (null);
      this.initial = o.initial || {};
      this.steps = Array.isArray(o.story) ? o.story : o.story?.steps || [];
      this.storyStates = /** @type {any[]|null} */ (null);
      this.index = -1;
      this.dirty = false;
      this.playing = false;
      this.epoch = 0;
      this.cacheSize = o.cacheSize || 96;
      this.cache = new Map();
      this.stats = { queries: 0, hits: 0, engineQueries: 0 };
      /** @type {Map<string, Set<Function>>} */
      this.listeners = new Map();
      this.state = normalize(applyPatch(defaults(), this.initial));
      this.unframe = noop;
      this.ready = o.engine ? this.attach(o.engine) : Promise.resolve(null);
    }
    on(/** @type {string} */ type, /** @type {Function} */ fn) {
      const set = this.listeners.get(type) || this.listeners.set(type, new Set()).get(type);
      /** @type {Set<Function>} */ (set).add(fn);
      return () => { this.listeners.get(type)?.delete(fn); };
    }
    emit(/** @type {string} */ type, /** @type {any} */ detail) { for (const fn of [...(this.listeners.get(type) || [])]) { try { fn(detail); } catch (e) { (root.console || console).error(e); } } }
    /** Connects a (new) engine: a re-entered slide gets a fresh worker while the navigation state is kept. */
    async attach(/** @type {any} */ engine) {
      const g = ++this.epoch;
      this.unframe();
      this.engine = engine;
      this.playing = false;
      const struct = await engine.structure();
      if (g !== this.epoch) return null;
      if (!this.struct || this.struct.id !== struct.id || this.struct.events !== struct.events) { this.cache.clear(); this.storyStates = null; }
      this.struct = struct;
      this.unframe = engine.onFrame((/** @type {any} */ f) => { if (g === this.epoch) this.onFrame(f); });
      if (!this.storyStates) {
        this.storyStates = await resolveStory(this.initial, this.steps, { struct, query: q => engine.query(q) });
        if (g !== this.epoch) return null;
        if (this.storyStates.length && this.index < 0) { this.index = 0; this.state = { ...this.storyStates[0] }; }
      }
      this.state = normalize(this.state, struct);
      await engine.setSpeed(this.state.speed);
      await engine.seek(this.state.t);
      if (g !== this.epoch) return null;
      this.emit("ready", struct);
      this.emit("change", { changed: [...STATE_KEYS], source: "engine" });
      return struct;
    }
    /** Releases the engine (the slide closes the worker); the navigation state survives for the next attach. */
    detach() { this.epoch++; this.unframe(); this.unframe = noop; this.engine = null; this.playing = false; }
    onFrame(/** @type {any} */ f) {
      this.frame = f;
      if (f.status !== "RUNNING" && this.playing && (f.status === "COMPLETED" || f.status === "PAUSED")) this.playing = f.status === "RUNNING";
      if (Math.abs(f.t - this.state.t) > 0.5) this.state = { ...this.state, t: f.t };
      this.emit("frame", f);
    }
    /**
     * Updates the shared navigation state. source "user" marks the explorer as departed from the story (enables
     * Return to story); "story", "link" and "api" do not. Returns the changed keys.
     */
    set(/** @type {any} */ patch, /** @type {{ source?: string }} */ o = {}) {
      const source = o.source || "api";
      const next = normalize(applyPatch(this.state, patch), this.struct);
      const changed = STATE_KEYS.filter(k => JSON.stringify(next[k]) !== JSON.stringify(this.state[k]));
      if (!changed.length) return changed;
      this.state = next;
      if (source === "user") this.dirty = true;
      if (changed.includes("t") && source !== "frame") this.engine?.seek(next.t).catch(noop);
      if (changed.includes("speed")) this.engine?.setSpeed(next.speed)?.catch?.(noop);
      this.emit("change", { changed, source });
      return changed;
    }
    /** Selects a record ("kind:id" or null), optionally moving the playhead to it. */
    async select(/** @type {string|null} */ r, o = /** @type {{ source?: string, seek?: boolean }} */ ({})) {
      const p = parseRef(r);
      const patch = /** @type {any} */ ({ sel: p ? r : "" });
      let detail = null;
      if (p && this.engine) {
        detail = await this.inspect(r);
        const at = detail?.record?.t ?? detail?.event?.t ?? (p.kind === "session" ? detail?.session?.start : null);
        if (o.seek && at != null) patch.t = at;
      }
      this.set(patch, { source: o.source || "user" });
      return detail;
    }
    inspect(/** @type {string} */ r) {
      const p = parseRef(r);
      if (!p || !this.engine) return Promise.resolve(null);
      return this.engine.inspect(inspectArg(p));
    }
    /** Runs one engine query through the bounded LRU cache (results are immutable for a given recording set). */
    query(/** @type {any} */ q) {
      this.stats.queries++;
      const key = JSON.stringify(q);
      const hit = this.cache.get(key);
      if (hit) { this.stats.hits++; this.cache.delete(key); this.cache.set(key, hit); return hit; }
      if (!this.engine) return Promise.reject(new Error("no engine"));
      this.stats.engineQueries++;
      const p = this.engine.query(q);
      this.cache.set(key, p);
      p.catch(() => this.cache.delete(key));
      while (this.cache.size > this.cacheSize) this.cache.delete(this.cache.keys().next().value);
      return p;
    }
    /** The `where` clause for a collection from the shared filters (only the filters that apply to it). */
    where(/** @type {string} */ from, /** @type {any} */ extra = {}) {
      const f = this.state.filter, w = /** @type {any} */ ({});
      if (f.text) w.text = f.text;
      if (this.state.session) w.session = this.state.session;
      for (const [k, colls] of Object.entries(FILTER_SCOPE)) if (f[k] && colls.includes(from)) w[k] = f[k];
      return { ...w, ...extra };
    }
    /** The rendering context passed to modules. */
    context(/** @type {{ width?: number, height?: number, mode?: string }} */ size = {}) {
      const struct = this.struct, state = this.state;
      const range = state.range || [0, Math.max(1, struct?.duration || 1)];
      const span = range[1] - range[0];
      const width = Math.max(320, size.width || 1200), height = Math.max(200, size.height || 640);
      const models = (struct?.models || []).map((/** @type {any} */ m) => m.id);
      const sessions = new Map((struct?.sessions || []).map((/** @type {any} */ s) => [s.id, s]));
      return {
        struct, state, range, span, width, height, mode: size.mode || state.mode,
        zoom: zoomLevel(span), budget: clamp(Math.round(width / 6), 24, 400), binsN: clamp(Math.round(width / 8), 8, 400),
        where: (/** @type {string} */ from, /** @type {any} */ extra) => this.where(from, extra),
        sessions, selected: state.sel, highlight: new Set(state.highlight),
        modelColor: (/** @type {string} */ id) => PALETTE[Math.max(0, models.indexOf(id)) % PALETTE.length],
        modelShape: (/** @type {string} */ id) => SHAPES[Math.max(0, models.indexOf(id)) % SHAPES.length],
        sessionLabel: (/** @type {string} */ id) => sessions.get(id)?.label || id || "—",
        reducedMotion: prefersReducedMotion(), explorer: this,
        fmt, esc, ref, itemRef, scale, shape, detailed, treemap, packRows, PALETTE,
      };
    }
    /** Runs a module's declared queries; resolves to { name: result } (null when the module has no data needs). */
    async data(/** @type {any} */ mod, /** @type {any} */ ctx) {
      const qs = mod.query ? mod.query(ctx) || {} : {};
      const entries = await Promise.all(Object.entries(qs).map(async ([k, q]) => [k, q ? await this.query(q).catch(e => ({ error: String(e?.message || e), total: 0 })) : null]));
      return Object.fromEntries(entries);
    }
    // playback over the single logical clock
    async play() { if (!this.engine) return; this.playing = true; this.emit("playback", true); await this.engine.play(); }
    async pause() { this.playing = false; this.emit("playback", false); await this.engine?.pause(); }
    toggle() { return this.playing ? this.pause() : this.play(); }
    async stepForward(n = 1) { this.playing = false; this.dirty = true; await this.engine?.step(n); }
    async stepBack() {
      if (!this.engine) return;
      await this.pause();
      const s = await this.engine.stateAt(Math.max(0, this.state.t - 1));
      this.set({ t: s?.recent?.[0]?.t ?? 0 }, { source: "user" });
    }
    // story
    get storyLength() { return this.steps.length; }
    caption() { const s = this.steps[this.index]; return s ? s.caption || s.label || "" : ""; }
    /** Moves to story step i (resolved state), reusing the replay engine; returns false outside the story. */
    async goto(/** @type {number} */ i) {
      if (!this.storyStates || i < 0 || i >= this.storyStates.length) return false;
      this.index = i;
      this.dirty = false;
      const step = this.steps[i];
      if (this.playing) await this.pause();
      this.set(this.storyStates[i], { source: "story" });
      this.dirty = false;
      if (step.play && !prefersReducedMotion()) this.play().catch(noop);
      this.emit("story", { index: i, step, caption: this.caption() });
      return true;
    }
    next() { return this.goto(this.index + 1); }
    prev() { return this.goto(this.index - 1); }
    /** Restores the current story step's configuration after free exploration. */
    returnToStory() { return this.goto(Math.max(0, this.index)); }
    /** Deep-link value for the current configuration. */
    link() { return encodeState(this.state, { story: this.index, dirty: this.dirty }); }
    /** Applies a deep-link value (from `&uas=`). */
    async restore(/** @type {string} */ value) {
      const { patch, story, dirty } = decodeState(value);
      if (story >= 0 && this.storyStates?.[story]) await this.goto(story);
      if (Object.keys(patch).length) this.set(patch, { source: "link" });
      this.dirty = dirty || (story < 0 && Object.keys(patch).length > 0 && this.steps.length > 0);
      this.emit("change", { changed: [], source: "link" });
    }
    async close() { const e = this.engine; this.detach(); this.listeners.clear(); if (e) await e.close(); }
  }

  // ---------- DOM explorer ----------
  const CSS = `
.uasx { --uas-fg: currentColor; --uas-dim: color-mix(in srgb, currentColor 58%, transparent); --uas-faint: color-mix(in srgb, currentColor 9%, transparent);
  --uas-line: color-mix(in srgb, currentColor 16%, transparent); --uas-hi: currentColor; --uas-bad: #D55E00; --uas-ok: #009E73; --uas-warn: #E69F00; --uas-sel: #58A6FF;
  position: relative; display: grid; grid-template-rows: auto auto minmax(0, 1fr) auto; gap: 8px; min-height: 0; height: 100%; font: 400 16px/1.35 var(--sans, system-ui); color: inherit; }
.uasx :is(button, select, input) { font: inherit; font-size: 14px; color: inherit; background: transparent; border: 1px solid transparent; border-radius: 6px; padding: 3px 8px; min-height: 30px; }
.uasx :is(select, input[type="search"]) { border-color: var(--uas-line); background: var(--uas-faint); }
.uasx select option { color: initial; }
.uasx button { cursor: pointer; color: var(--uas-dim); } .uasx button:hover:not(:disabled) { background: var(--uas-faint); color: inherit; } .uasx button:disabled { opacity: .4; cursor: default; }
.uasx button[aria-pressed="true"] { color: inherit; background: color-mix(in srgb, var(--uas-sel) 22%, transparent); border-color: color-mix(in srgb, var(--uas-sel) 60%, transparent); }
.uasx :is(button, select, input, [tabindex]):focus-visible { outline: 2px solid var(--uas-sel); outline-offset: 1px; }
.uasx-bar, .uasx-transport { display: flex; flex-wrap: wrap; align-items: center; gap: 4px 6px; }
.uasx-bar { border-bottom: 1px solid var(--uas-line); padding-bottom: 4px; }
.uasx-modes { display: flex; gap: 2px; margin-right: auto; }
.uasx-modes [role="tab"] { border-radius: 6px 6px 0 0; border: 0; border-bottom: 2px solid transparent; margin-bottom: -5px; padding: 4px 10px 6px; font-weight: 500; }
.uasx-modes [role="tab"][aria-selected="true"] { color: inherit; border-bottom-color: var(--uas-sel); background: transparent; }
.uasx-sep { width: 1px; height: 20px; background: var(--uas-line); margin: 0 2px; }
.uasx-caption { grid-row: 1; margin: 0; font: 500 19px/1.3 var(--sans, system-ui); }
.uasx-bar { grid-row: 2; } .uasx-main { grid-row: 3; } .uasx-transport { grid-row: 4; }
.uasx-main { display: grid; grid-template-columns: minmax(0, 1fr); gap: 14px; min-height: 0; }
.uasx-main.uasx-hasside { grid-template-columns: minmax(0, 1fr) minmax(260px, 22%); }
.uasx-g { display: contents; } .uasx .uasx-off { display: none !important; }
.uasx-views { display: grid; grid-auto-flow: column; grid-auto-columns: minmax(0, 1fr); gap: 16px; min-height: 0; }
.uasx-pane { position: relative; min-width: 0; min-height: 0; overflow: auto; padding: 2px; scrollbar-width: thin; }
.uasx-pane:not([hidden]) + .uasx-pane:not([hidden]) { border-left: 1px solid var(--uas-line); padding-left: 16px; }
.uasx-pane > h3 { position: absolute; width: 1px; height: 1px; overflow: hidden; clip: rect(0 0 0 0); white-space: nowrap; margin: 0; }
.uasx-views[data-split] .uasx-pane > h3 { position: static; width: auto; height: auto; clip: auto; margin: 0 0 4px; font: 600 13px/1.2 var(--sans, system-ui); color: var(--uas-dim); text-transform: uppercase; letter-spacing: .04em; }
.uasx-side { position: relative; display: flex; flex-direction: column; gap: 8px; min-height: 0; overflow: hidden; border-left: 1px solid var(--uas-line); padding-left: 14px; }
.uasx-side:not(.uasx-open) { display: none; }
.uasx-close { position: absolute; top: 0; right: 0; z-index: 1; min-height: 26px !important; padding: 0 8px !important; font-size: 18px !important; }
.uasx-tracks { flex: none; max-height: 50%; overflow: auto; padding-right: 30px; }
.uasx-tracks ol { list-style: none; margin: 0; padding: 0; display: grid; gap: 2px; } .uasx-tracks li { display: flex; gap: 2px; align-items: center; font-size: 14px; }
.uasx-tracks li label { flex: 1; } .uasx-tracks li button { padding: 0 6px; min-height: 24px; }
.uasx-inspect { flex: 1; min-height: 0; overflow: auto; font-size: 14px; padding-right: 30px; }
.uasx-tracks:not([hidden]) + .uasx-inspect { border-top: 1px solid var(--uas-line); padding-top: 8px; }
.uasx-inspect h4 { margin: 0 0 6px; font: 600 17px/1.25 var(--sans, system-ui); } .uasx-inspect dl { display: grid; grid-template-columns: auto 1fr; gap: 2px 10px; margin: 6px 0; }
.uasx-inspect dt { color: var(--uas-dim); } .uasx-inspect dd { margin: 0; font-family: var(--mono, monospace); font-size: 13px; overflow-wrap: anywhere; }
.uasx-inspect pre { max-height: 220px; overflow: auto; font: 12px/1.3 var(--mono, monospace); background: var(--uas-faint); padding: 6px; border-radius: 6px; white-space: pre-wrap; }
.uasx-inspect nav { display: flex; flex-wrap: wrap; gap: 4px; margin: 4px 0; } .uasx-inspect nav button { font-size: 13px; min-height: 36px; padding: 1px 7px; border-color: var(--uas-line); }
.uasx-inspect summary { min-height: 36px; padding: 7px 0; box-sizing: border-box; cursor: pointer; } /* 24px targets at a 2/3-scale deck */
.uasx-prov { font-size: 12px; padding: 0 5px; border-radius: 4px; border: 1px solid var(--uas-line); margin-left: 4px; font-family: var(--mono, monospace); }
.uasx-prov[data-p="recorded"] { border-color: var(--uas-ok); } .uasx-prov[data-p="derived"] { border-color: var(--uas-sel); } .uasx-prov[data-p="estimate"] { border-style: dashed; border-color: var(--uas-warn); } .uasx-prov[data-p="unavailable"] { opacity: .7; border-style: dotted; }
.uasx-transport { border-top: 1px solid var(--uas-line); padding-top: 6px; }
.uasx-transport input[type="range"] { flex: 1; min-width: 200px; accent-color: var(--uas-sel); background: transparent; border: 0; }
.uasx-clock { font: 500 14px/1 var(--mono, monospace); min-width: 11ch; text-align: center; color: var(--uas-dim); }
.uasx-live { flex-basis: 100%; margin: 0; font: 13px/1.3 var(--mono, monospace); color: var(--uas-dim); }
.uasx-caption:empty { display: none; }
.uasx-story[hidden] { display: none; }
.uasx-sr { position: absolute; width: 1px; height: 1px; overflow: hidden; clip: rect(0 0 0 0); white-space: nowrap; }
.uasx svg { display: block; overflow: visible; font-family: var(--sans, system-ui); }
.uasx svg text { fill: currentColor; font-size: 13px; } .uasx svg .dim { fill: var(--uas-dim); } .uasx svg .mono { font-family: var(--mono, monospace); font-size: 12px; }
.uasx svg [data-ref], .uasx svg [data-act], .uasx svg [data-zoom] { cursor: pointer; }
.uasx svg [data-ref]:focus, .uasx svg [data-lane]:focus { outline: none; } .uasx svg [data-ref]:focus-visible > :first-child { stroke: var(--uas-sel); stroke-width: 3px; }
.uasx svg .sel > :first-child, .uasx svg .hl > :first-child { stroke: var(--uas-hi); stroke-width: 2.5px; }
.uasx svg [data-lane]:focus-visible > .lane-bg { stroke: var(--uas-sel); stroke-width: 2px; }
.uasx svg .agg { fill: url(#uasx-hatch); stroke: var(--uas-dim); stroke-width: .5px; }
.uasx svg [data-future] { fill: var(--uasx-bgfade, rgba(13,17,23,.55)); pointer-events: none; }
.uasx svg [data-playhead] { stroke: var(--uas-sel); stroke-width: 2px; pointer-events: none; }
.uasx svg .brush { fill: color-mix(in srgb, var(--uas-sel) 25%, transparent); stroke: var(--uas-sel); }
.uasx ul[role="tree"], .uasx ul[role="group"] { list-style: none; margin: 0; padding-left: 18px; } .uasx ul[role="tree"] { padding-left: 0; }
.uasx li[role="treeitem"] > div { display: flex; gap: 10px; align-items: baseline; padding: 2px 4px; border-radius: 4px; } .uasx li[role="treeitem"]:focus-visible > div { outline: 2px solid var(--uas-sel); }
.uasx [role="treeitem"] button { min-width: 36px; } /* adjacent row buttons keep 24px targets when a 1920px deck renders at 2/3 scale */
.uasx table { border-collapse: collapse; font-size: 14px; } .uasx th, .uasx td { padding: 2px 8px; text-align: left; border-bottom: 1px solid var(--uas-line); } .uasx td.n { text-align: right; font-family: var(--mono, monospace); }
.uasx .uasx-kpis { display: flex; flex-wrap: wrap; gap: 8px; margin: 0 0 6px; } .uasx .uasx-kpis > div { border: 1px solid var(--uas-line); border-radius: 6px; padding: 3px 8px; font-size: 14px; } .uasx .uasx-kpis b { font: 600 18px/1.2 var(--mono, monospace); display: block; }
.uasx .uasx-note { color: var(--uas-dim); font-size: 13px; margin: 2px 0; }
.uasx-fs { position: fixed; inset: 0; z-index: 2147483000; box-sizing: border-box; padding: 18px 24px 14px; background: #0d1117; color: #e6edf3; overflow: hidden; }
.uasx-fs > .uasx { height: 100%; }
@media (prefers-reduced-motion: reduce) { .uasx * { transition: none !important; animation: none !important; } }
`;
  function injectCss(/** @type {Document} */ doc) {
    if (!doc || doc.getElementById("uasx-css")) return;
    const s = doc.createElement("style");
    s.id = "uasx-css";
    s.textContent = CSS;
    doc.head.appendChild(s);
  }
  const HATCH = S("defs", null, S("pattern", { id: "uasx-hatch", width: 6, height: 6, patternUnits: "userSpaceOnUse", patternTransform: "rotate(45)" },
    S("rect", { width: 6, height: 6, fill: "currentColor", opacity: ".10" }), S("line", { x1: 0, y1: 0, x2: 0, y2: 6, stroke: "currentColor", "stroke-width": 2, opacity: ".45" })));
  /** A time axis group the explorer animates each frame: the playhead line and the dimmed future (no re-render). */
  function playhead(/** @type {any} */ ctx, /** @type {number} */ x0, /** @type {number} */ x1, /** @type {number} */ y0, /** @type {number} */ y1, dir = "x", r = ctx.range) {
    const X = dir === "x";
    return S("g", { "data-axis": true, "data-dir": dir, "data-r0": r[0], "data-r1": r[1], "data-p0": X ? x0 : y0, "data-p1": X ? x1 : y1, "data-q0": X ? y0 : x0, "data-q1": X ? y1 : x1 },
      S("rect", { "data-future": true, x: x1, y: y0, width: 0, height: y1 - y0 }), S("line", { "data-playhead": true, x1: x0, x2: x0, y1: y0, y2: y1 }));
  }
  function movePlayheads(/** @type {Element} */ el, /** @type {number} */ t) {
    for (const g of el.querySelectorAll("[data-axis]")) {
      const r0 = +(/** @type {any} */ (g).dataset.r0), r1 = +(/** @type {any} */ (g).dataset.r1), p0 = +(/** @type {any} */ (g).dataset.p0), p1 = +(/** @type {any} */ (g).dataset.p1);
      const q0 = +(/** @type {any} */ (g).dataset.q0), q1 = +(/** @type {any} */ (g).dataset.q1);
      const p = clamp(p0 + ((t - r0) / Math.max(1e-9, r1 - r0)) * (p1 - p0), p0, p1);
      const line = g.querySelector("[data-playhead]"), fut = g.querySelector("[data-future]");
      const off = t < r0 || t > r1;
      if ((/** @type {any} */ (g).dataset.dir) === "y") {
        line?.setAttribute("x1", String(q0)); line?.setAttribute("x2", String(q1)); line?.setAttribute("y1", String(p)); line?.setAttribute("y2", String(p));
        if (fut) { fut.setAttribute("x", String(q0)); fut.setAttribute("width", String(q1 - q0)); fut.setAttribute("y", String(p)); fut.setAttribute("height", String(Math.max(0, p1 - p))); }
      } else {
        line?.setAttribute("x1", String(p)); line?.setAttribute("x2", String(p));
        if (fut) { fut.setAttribute("x", String(p)); fut.setAttribute("width", String(Math.max(0, p1 - p))); }
      }
      line?.setAttribute("visibility", off ? "hidden" : "visible");
    }
  }
  /**
   * Timed HTML rows (`data-at="<ms>"`, in time order) get `uasx-future` after the playhead and `uasx-next` on the first
   * future row. While playing, the pane follows the newest past row; a paused pane is never scrolled.
   */
  function moveTimedRows(/** @type {any} */ pane, /** @type {number} */ t, /** @type {boolean} */ running) {
    const rows = pane.querySelectorAll("[data-at]");
    if (!rows.length) return;
    let last = null, next = null;
    for (const n of rows) {
      const fut = +n.dataset.at > t;
      n.classList.toggle("uasx-future", fut);
      n.classList.toggle("uasx-next", fut && !next);
      if (!fut) last = n; else if (!next) next = n;
    }
    if (!running || !last?.getBoundingClientRect) return;
    const p = pane.getBoundingClientRect(), r = last.getBoundingClientRect();
    if (r.bottom > p.bottom - 8) pane.scrollTop += r.bottom - p.bottom + 48;
    else if (r.top < p.top) pane.scrollTop -= p.top - r.top + 48;
  }
  /** Provenance badge: recorded | derived | estimate | unavailable. */
  const prov = (/** @type {string} */ p, /** @type {string} */ title = "") => E("span", { class: "uasx-prov", "data-p": p, title: title || p }, p);

  /** Describes the summary line at the playhead (also the screen-reader live summary when paused). */
  function summarize(/** @type {any} */ v, /** @type {any} */ struct) {
    if (!v) return "";
    const tt = v.totals || {};
    const parts = [`t ${fmt.clock(v.t)} / ${fmt.clock(struct?.duration || 0)}`, `${v.cursor}/${v.total} events`, `${tt.calls || 0} inference calls`];
    if (tt.input != null) parts.push(`${fmt.tok(tt.input)} in, ${fmt.tok(tt.output)} out`);
    parts.push(tt.costN ? `${fmt.aic(tt.aic)} derived (${tt.costN}/${tt.calls} calls priced)` : "cost unavailable so far");
    parts.push(`${(v.active || []).length} active agent(s)`, `${tt.tools || 0} tool calls`);
    if (tt.blocked) parts.push(`${tt.blocked} blocked`);
    const phase = Object.values(v.phase || {});
    if (phase.length) parts.push(`phase ${phase.join(", ")}`);
    return parts.join(" · ");
  }

  /** Inspector nodes for an inspect() detail. Payloads come from sanitized recordings; still truncated for display. */
  function inspector(/** @type {any} */ d, /** @type {any} */ ctx) {
    if (!d) return E("p", { class: "uasx-note" }, "Select a mark, row or list item to inspect it. Enter inspects the focused item; Escape returns the keyboard to the deck.");
    const kv = (/** @type {[string, any][]} */ rows) => E("dl", null, rows.filter(([, v]) => v != null && v !== "").map(([k, v]) => [E("dt", null, k), E("dd", null, v)]));
    const btn = (/** @type {string} */ r, /** @type {string} */ label) => E("button", { type: "button", "data-ref": r }, label);
    const path = (d.path || []).map((/** @type {any} */ p, /** @type {number} */ i) => [i ? " › " : "", btn(ref("session", p.id), `${p.kind === "subagent" ? "⑂ " : ""}${p.label}`)]);
    const views = E("nav", { "aria-label": "Open in view" }, ctx.views.map((/** @type {any} */ m) => E("button", { type: "button", "data-mode": m.id }, `${m.glyph || ""} ${m.label}`)));
    if (d.kind === "session") {
      const s = d.session, m = s.metrics || {}, inc = s.inclusive || {};
      return [E("h4", null, `● ${s.label} `, E("span", { class: "uasx-note" }, s.kind)), E("nav", { "aria-label": "Session path" }, path), kv([
        ["relation", `${s.relation ?? ""}` + (s.evidence ? ` (fork ${s.evidence.fork != null ? "recorded" : "not recorded"}, join ${s.evidence.join != null ? "recorded" : "not recorded"})` : "")],
        ["lifetime", `${fmt.clock(s.start)} → ${fmt.clock(s.end)} (${fmt.ms(s.end - s.start)})${s.open ? " · open (no completion recorded)" : ""}`],
        ["models", (s.models || []).join(", ") || "none recorded"],
        ["calls", `${m.calls} own · ${inc.calls} incl. children`],
        ["tokens in/out", `${fmt.tok(m.input)} / ${fmt.tok(m.output)} own`],
        ["cache read", fmt.tok(m.cacheRead)],
        ["cost", [`${fmt.aic(s.cost?.exclusive?.value)} own `, prov(s.cost?.exclusive?.kind || "unavailable", s.cost?.exclusive?.source), ` · ${fmt.aic(s.cost?.inclusive?.value)} incl.`]],
        ["busy", `${fmt.ms(m.busyMs)} of ${fmt.ms(m.durationMs)}`],
        ["tools", `${m.tools} (${m.toolFailures} failed) · args ${fmt.chars(m.argChars)} · results ${fmt.chars(m.resultChars)}`],
        ["peak context", m.peakContext ? fmt.tok(m.peakContext) : "unavailable"],
      ]), E("nav", { "aria-label": "Children" }, (s.children || []).map((/** @type {string} */ c) => btn(ref("session", c), `↳ ${ctx.sessionLabel(c)}`))), views];
    }
    const r = d.record || {}, e = d.event || {};
    const title = { call: "◆ Inference call", tool: "⚒ Tool call", rpc: "⧉ MCP message", network: "⌁ Network request", security: "⛨ Security decision", safeOutput: "✉ Safe output", compaction: "▤ Compaction", event: `${d.category?.glyph || "·"} ${e.type || "Event"}` }[/** @type {string} */ (d.kind)] || d.kind;
    const str = (/** @type {any} */ v) => (v == null ? "" : String(v));
    const rows = /** @type {[string, any][]} */ ([["time", `${fmt.clock(r.t ?? e.t)}${r.t1 != null ? ` → ${fmt.clock(r.t1)}` : ""}`], ["session", d.session ? btn(ref("session", d.session), ctx.sessionLabel(d.session)) : ""]]);
    if (d.kind === "call") {
      const tk = r.tokens;
      rows.push(["model", `${r.model || "unrecorded"}${r.provider ? ` · ${r.provider}` : ""}`], ["purpose", str(r.purpose)], ["latency", fmt.ms(r.latencyMs)]);
      if (tk) rows.push(["input", `${fmt.tok(tk.prompt)} (cached ${fmt.tok(tk.cacheRead)}, uncached ${fmt.tok(tk.uncached)})`], ["output", `${fmt.tok(tk.output)}${tk.reasoning ? ` · reasoning ${fmt.tok(tk.reasoning)}` : ""}`]);
      else rows.push(["tokens", "unavailable"]);
      rows.push(["cost", [`${fmt.aic(r.cost?.value)} `, prov(r.cost?.kind || "unavailable", r.cost?.source)]]);
      if (r.window) rows.push(["context", [`${fmt.tok(tk?.prompt)} of ${fmt.tok(r.window)} (${fmt.pct((tk?.prompt || 0) / r.window)}) `, prov("recorded", r.windowSource)]]);
    } else if (d.kind === "tool") {
      rows.push(["tool", str(r.name)], ["server", `${r.server || "—"}${r.serverSource ? ` (${r.serverSource})` : ""}`], ["outcome", r.open ? "no completion recorded" : r.ok === false ? "failed" : "ok"], ["duration", fmt.ms(r.durationMs)],
        ["arguments", [`${fmt.chars(r.args?.chars)}${r.args?.bytes != null ? ` · ${fmt.bytes(r.args.bytes)}` : ""} `, prov(r.args?.chars != null ? "recorded" : "unavailable", r.args?.source)]],
        ["result", [`${fmt.chars(r.result?.chars)}${r.result?.bytes != null ? ` · ${fmt.bytes(r.result.bytes)}` : ""} `, prov(r.result?.chars != null ? "recorded" : "unavailable", r.result?.source)]]);
    } else if (d.kind === "security") {
      rows.push(["decision", `${str(r.severity)} · ${str(r.kind)}`], ["label", str(r.label)]);
      if (r.cause) rows.push(["trigger", str(r.cause)]);
      if (r.host) rows.push(["destination", str(r.host)]);
      if (r.server) rows.push(["server", str(r.server)]);
    } else if (d.kind === "network") {
      rows.push(["host", str(r.host)], ["verdict", str(r.verdict)], ["method", str(r.method)], ["status", str(r.status)]);
    } else if (d.kind === "safeOutput") {
      rows.push(["type", str(r.type)], ["status", str(r.status)], ["staged", r.staged == null ? "not recorded" : String(r.staged)], ["executed", r.execution ? `${fmt.clock(r.execution.t)} ${r.execution.status || ""}` : "not recorded"]);
    } else if (d.kind === "rpc") {
      rows.push(["server", str(r.server)], ["method", str(r.method)], ["tool", str(r.tool)], ["latency", fmt.ms(r.latencyMs)], ["error", str(r.error)]);
    } else if (d.kind === "compaction") {
      rows.push(["tokens", `${fmt.tok(r.pre)} → ${fmt.tok(r.post)}`], ["trigger", str(r.trigger)], ["status", str(r.status)]);
    }
    if (d.context && d.kind !== "call") rows.push(["context then", `${fmt.tok(d.context.tokens)}${d.context.window ? ` of ${fmt.tok(d.context.window)}` : ""}`]);
    const L = d.linked || {};
    const links = [
      L.delegate ? btn(ref("session", L.delegate), "⑂ delegated session") : "",
      L.nextCall != null ? btn(ref("call", L.nextCall), "◆ next inference call") : "",
      ...(L.tools || []).map((/** @type {number} */ x) => btn(ref("tool", x), `⚒ tool #${x}`)),
      ...(L.precedingTools || []).map((/** @type {number} */ x) => btn(ref("tool", x), `⚒ preceding tool #${x}`)),
      ...(r.overlap || []).map((/** @type {number} */ x) => btn(ref("tool", x), `⚒ overlapping tool #${x} (temporal only)`)),
      r.call != null && d.kind !== "call" ? btn(ref("call", r.call), "◆ inference call") : "",
    ].filter(Boolean);
    const data = e.data ? JSON.stringify(e.data, null, 1) : "";
    return [E("h4", null, title), E("nav", { "aria-label": "Session path" }, path), kv(rows), links.length ? E("nav", { "aria-label": "Linked records" }, links) : null, views,
      e.type ? E("details", null, E("summary", null, `UAS event ${e.type} (line ${e.line ?? "?"}, sanitized)`), E("pre", null, data.length > 4000 ? `${data.slice(0, 4000)}\n… (${data.length - 4000} more characters)` : data)) : null];
  }

  // ---------- built-in controls ----------
  /** Groups of built-in controls a slide author can hide (`controls: { link: false }`); aliases cover several. */
  const CONTROLS = ["caption", "modes", "split", "session", "search", "filters", "zoom", "tracks", "story", "link", "fullscreen", "inspector", "playback", "scrubber", "speed", "summary"];
  const CONTROL_ALIASES = /** @type {Record<string, string[]>} */ ({
    all: CONTROLS,
    toolbar: ["modes", "split", "session", "search", "filters", "zoom", "tracks", "story", "link", "fullscreen"],
    transport: ["playback", "scrubber", "speed", "summary"],
  });
  /**
   * The visible built-in controls: every group is shown unless `base` (the slide's `controls`) or `step` (the current
   * story step's `controls`) turns it off. Within one object aliases apply first, so `{ toolbar: false, modes: true }`
   * keeps only the view tabs; a step's settings override the slide's. Unknown names are reported in `unknown`.
   * @param {Record<string, boolean>|null|undefined} base @param {Record<string, boolean>|null|undefined} [step]
   */
  function resolveControls(base, step) {
    const on = /** @type {Record<string, boolean>} */ (Object.fromEntries(CONTROLS.map(g => [g, true])));
    const unknown = /** @type {string[]} */ ([]);
    for (const o of [base, step]) {
      if (!o || typeof o !== "object") continue;
      for (const [k, v] of Object.entries(o)) if (CONTROL_ALIASES[k]) for (const g of CONTROL_ALIASES[k]) on[g] = v !== false;
      for (const [k, v] of Object.entries(o)) {
        if (CONTROL_ALIASES[k]) continue;
        if (CONTROLS.includes(k)) on[k] = v !== false; else unknown.push(k);
      }
    }
    return { on, unknown };
  }

  /**
   * Mounts the explorer UI into `el`. Returns { el, explorer, render, destroy }. The DOM survives engine changes.
   * @param {HTMLElement} el @param {Explorer} explorer @param {{ title?: string, panes?: boolean, onLink?: (v: string) => void, controls?: Record<string, boolean> }} [o]
   */
  function mount(el, explorer, o = {}) {
    const doc = el.ownerDocument;
    injectCss(doc);
    const views = () => modules("view").filter(m => !explorer.struct || !m.available || m.available(explorer.struct) === true);
    el.classList.add("uasx");
    el.setAttribute("role", "region");
    el.setAttribute("aria-label", `UAS explorer${o.title ? `: ${o.title}` : ""}`);
    const btn = (/** @type {Record<string, any>} */ a, /** @type {any[]} */ ...kids) => E("button", { type: "button", ...a }, ...kids);
    const sel = (/** @type {string} */ id, /** @type {string} */ label, /** @type {Record<string, any>} */ a) => [E("label", { class: "uasx-sr", for: id }, label), E("select", { id, ...a })];
    const sep = () => E("span", { class: "uasx-sep" });
    fill(el, [
      E("p", { class: "uasx-caption", "data-group": "caption", "data-out": "caption", "aria-live": "polite" }),
      E("div", { class: "uasx-bar", role: "toolbar", "aria-label": "Explorer controls" },
        E("div", { class: "uasx-modes", role: "tablist", "aria-label": "Visualization", "data-group": "modes", "data-out": "modes" }),
        E("span", { class: "uasx-g", "data-group": "split" }, sel("uasx-split", "Side-by-side view", { "data-ctl": "split", title: "Side-by-side view" })),
        sep(),
        E("span", { class: "uasx-g", "data-group": "session" }, sel("uasx-session", "Session", { "data-ctl": "session", title: "Focus a session and its children" }),
          btn({ "data-act": "parent", title: "Go to the parent session (Backspace)" }, "↰ Parent")),
        sep(),
        E("span", { class: "uasx-g", "data-group": "search" }, E("label", { class: "uasx-sr", for: "uasx-q" }, "Search events"),
          E("input", { id: "uasx-q", type: "search", "data-ctl": "text", placeholder: "Search…", size: 12 })),
        E("span", { class: "uasx-g", "data-group": "filters" }, sel("uasx-cat", "Category", { "data-ctl": "cat", title: "Event category" }),
          sel("uasx-model", "Model", { "data-ctl": "model", title: "Model (inference and tools)" }), sel("uasx-tool", "Tool", { "data-ctl": "tool", title: "Tool" })),
        sep(),
        E("span", { class: "uasx-g", "data-group": "zoom" }, btn({ "data-act": "zoom-out", title: "Zoom out (-)", "aria-label": "Zoom out" }, "−"),
          btn({ "data-act": "zoom-fit", title: "Whole recording (0)" }, "Fit"), btn({ "data-act": "zoom-in", title: "Zoom in around the playhead (+)", "aria-label": "Zoom in" }, "+"),
          E("output", { class: "uasx-note", "data-out": "zoom" })),
        btn({ "data-group": "tracks", "data-act": "tracks", "aria-expanded": "false", "aria-controls": "uasx-tracks" }, "Tracks"),
        btn({ class: "uasx-story", "data-group": "story", "data-act": "story", hidden: true, title: "Restore the presenter's configuration" }, "↺ Return to story"),
        btn({ "data-group": "link", "data-act": "link", title: "Copy a link to this exact configuration" }, "Link"),
        btn({ "data-group": "fullscreen", "data-act": "fullscreen", "aria-pressed": "false", title: "Full screen (f); Escape exits", "aria-label": "Full screen" }, "⛶")),
      E("div", { class: "uasx-main" },
        E("div", { class: "uasx-views" }, E("div", { class: "uasx-pane", "data-pane": "0" }), E("div", { class: "uasx-pane", "data-pane": "1", hidden: true })),
        E("aside", { class: "uasx-side", "aria-label": "Details" },
          btn({ class: "uasx-close", "data-act": "close-side", title: "Close the details panel", "aria-label": "Close details" }, "×"),
          E("div", { class: "uasx-tracks", id: "uasx-tracks", "data-group": "tracks", hidden: true }, E("ol", { "aria-label": "Timeline tracks", "data-out": "tracks" })),
          E("section", { class: "uasx-inspect", "data-group": "inspector", "data-out": "inspect", "aria-live": "polite", "aria-label": "Inspector", tabindex: "-1" }))),
      E("div", { class: "uasx-transport", role: "group", "aria-label": "Playback" },
        E("span", { class: "uasx-g", "data-group": "playback" }, btn({ "data-act": "reset", "aria-label": "Back to the start" }, "⏮"),
          btn({ "data-act": "back", "aria-label": "Previous event (,)" }, "◀︎│"), btn({ "data-act": "play", "aria-label": "Play" }, "▶"), btn({ "data-act": "step", "aria-label": "Next event (.)" }, "│▶︎")),
        E("span", { class: "uasx-g", "data-group": "scrubber" }, E("input", { type: "range", "data-ctl": "t", min: 0, max: 1, step: "any", value: 0, "aria-label": "Playback position" }),
          E("output", { class: "uasx-clock", "data-out": "clock" }, "0:00")),
        E("span", { class: "uasx-g", "data-group": "speed" }, E("label", { class: "uasx-sr", for: "uasx-speed" }, "Speed"),
          E("select", { id: "uasx-speed", "data-ctl": "speed", title: "Playback speed (recording seconds per second)" }, [1, 4, 16, 64, 256, 1024].map(x => E("option", { value: x }, `${x}×`)))),
        E("p", { class: "uasx-live", "data-group": "summary", "data-out": "summary", "aria-live": "off" }),
        E("p", { class: "uasx-sr", "data-out": "describe", "aria-live": "polite" })),
    ]);
    const $ = (/** @type {string} */ s) => /** @type {any} */ (el.querySelector(s));
    const panes = [$('[data-pane="0"]'), $('[data-pane="1"]')];
    let gen = 0, rafId = 0, lastDescribe = "", inspected = /** @type {string|null} */ (null);
    const raf = root.requestAnimationFrame ? root.requestAnimationFrame.bind(root) : (/** @type {Function} */ f) => setTimeout(f, 16);
    const opt = (/** @type {string} */ v, /** @type {string} */ label, /** @type {string} */ cur) => E("option", { value: v, selected: v === cur }, label);

    function controls() {
      const s = explorer.state, st = explorer.struct;
      fill($('[data-out="modes"]'), views().map(m => E("button", { type: "button", role: "tab", "data-mode": m.id, "aria-selected": String(m.id === s.mode), title: m.label }, `${m.glyph || ""} ${m.label}`)));
      fill($('[data-ctl="split"]'), [opt("", "Single view", s.split), views().filter(m => m.id !== s.mode).map(m => opt(m.id, `+ ${m.label}`, s.split))]);
      if (st) {
        const order = [];
        const visit = (/** @type {string} */ id, /** @type {number} */ d) => { const x = st.sessions.find((/** @type {any} */ q) => q.id === id); if (!x) return; order.push([x, d]); for (const c of x.children || []) visit(c, d + 1); };
        for (const x of st.sessions.filter((/** @type {any} */ q) => !q.parent)) visit(x.id, 0);
        fill($('[data-ctl="session"]'), [opt("", "All sessions", s.session), order.map(([x, d]) => opt(x.id, `${" ".repeat(d * 2)}${x.kind === "subagent" ? "⑂ " : x.kind === "agent" ? "● " : ""}${x.label}`, s.session))]);
        fill($('[data-ctl="cat"]'), [opt("", "All categories", s.filter.cat), st.categories.filter((/** @type {any} */ c) => c.count).map((/** @type {any} */ c) => opt(c.id, `${c.glyph} ${c.label || c.id} (${c.count})`, s.filter.cat))]);
        fill($('[data-ctl="model"]'), [opt("", "All models", s.filter.model), st.catalogs.models.map((/** @type {string} */ m) => opt(m, m, s.filter.model))]);
        fill($('[data-ctl="tool"]'), [opt("", "All tools", s.filter.tool), st.catalogs.tools.slice(0, 300).map((/** @type {string} */ m) => opt(m, m, s.filter.tool))]);
        const tr = $('[data-ctl="t"]');
        tr.max = String(st.duration);
      }
      $('[data-ctl="text"]').value = s.filter.text;
      $('[data-ctl="speed"]').value = String(s.speed);
      $('[data-act="parent"]').disabled = !s.session || !explorer.struct?.sessions.find((/** @type {any} */ x) => x.id === s.session)?.parent;
      const story = $('[data-act="story"]');
      const storyHidden = !(explorer.steps.length && explorer.dirty);
      if (story.hidden !== storyHidden) { story.hidden = storyHidden; separators(); }
      $('[data-out="caption"]').textContent = explorer.caption();
      const ctx = explorer.context({ width: panes[0].clientWidth });
      $('[data-out="zoom"]').textContent = `${ctx.zoom.label} zoom · ${fmt.ms(ctx.span)}`;
      $('[data-out="zoom"]').title = `Showing ${ctx.zoom.reveal}`;
      fill($('[data-out="tracks"]'), s.tracks.map((/** @type {any} */ t, /** @type {number} */ i) => {
        const m = getModule(t.id, "track");
        const avail = explorer.struct && m.available ? m.available(explorer.struct) : true;
        const act = (/** @type {string} */ a, /** @type {string} */ label, /** @type {string} */ text, /** @type {Record<string, any>} */ more = {}) => E("button", { type: "button", "data-track-act": a, "data-i": i, "aria-label": label, ...more }, text);
        return E("li", null,
          E("label", null, E("input", { type: "checkbox", "data-track": t.id, checked: !!t.on }), ` ${m.glyph || ""} ${m.label}`, avail === true ? "" : [" ", E("span", { class: "uasx-note", title: avail }, "(not recorded)")]),
          act("up", `Move ${m.label} up`, "↑", { disabled: !i }), act("down", `Move ${m.label} down`, "↓", { disabled: i >= s.tracks.length - 1 }),
          act("less", "Less prominent", "−"), act("more", "More prominent", "+"),
          act("expand", `Expand ${m.label}`, "⤢", { "aria-pressed": String(!!t.expanded) }));
      }));
    }

    async function renderPanes() {
      const g = ++gen;
      const s = explorer.state;
      if (!explorer.engine || !explorer.struct) return;
      const ids = [s.mode, s.split].filter(Boolean);
      panes[1].hidden = ids.length < 2;
      panes[0].parentElement.toggleAttribute("data-split", ids.length > 1);
      const descs = [];
      for (let k = 0; k < 2; k++) {
        const pane = panes[k], id = ids[k];
        if (!id) { if (pane.dataset.mod) getModule(pane.dataset.mod, "view")?.dispose?.(pane); fill(pane, []); pane.dataset.mod = ""; continue; }
        const m = getModule(id, "view");
        const ctx = explorer.context({ width: pane.clientWidth - 14, height: pane.clientHeight - (ids.length > 1 ? 26 : 6), mode: id });
        const avail = m.available ? m.available(explorer.struct) : true;
        if (avail !== true) { fill(pane, [E("h3", null, `${m.glyph || ""} ${m.label}`), E("p", { class: "uasx-note" }, avail)]); continue; }
        let data;
        try { data = await explorer.data(m, ctx); } catch (e) { if (g === gen) fill(pane, E("p", { class: "uasx-note" }, `Could not query the recording: ${/** @type {any} */ (e)?.message || e}`)); continue; }
        if (g !== gen) return; // a newer render superseded this one: never paint stale results
        if (pane.dataset.mod && pane.dataset.mod !== id) getModule(pane.dataset.mod, "view")?.dispose?.(pane);
        pane.dataset.mod = id;
        const scroll = pane.scrollTop;
        fill(pane, [E("h3", { id: `uasx-h-${k}` }, `${m.glyph || ""} ${m.label}`), E("div", { "data-body": true })]);
        const body = pane.querySelector("[data-body]");
        m.render(body, data, ctx);
        const svg = body.querySelector("svg");
        if (svg && !svg.querySelector("#uasx-hatch")) svg.insertBefore(build(doc, HATCH), svg.firstChild);
        pane.scrollTop = scroll;
        descs.push(`${m.label}: ${m.describe(data, ctx)}`);
        markSelection();
      }
      if (g !== gen) return;
      frame(explorer.frame);
      const text = descs.join(" ");
      if (text !== lastDescribe) { lastDescribe = text; $('[data-out="describe"]').textContent = text; }
      for (const p of panes) p.setAttribute("aria-describedby", "");
    }
    function markSelection() {
      const s = explorer.state;
      for (const n of el.querySelectorAll("[data-ref].sel, [data-ref].hl")) n.classList.remove("sel", "hl");
      if (s.sel) for (const n of el.querySelectorAll(`.uasx-pane [data-ref="${CSS_ESC(s.sel)}"]`)) n.classList.add("sel");
      for (const h of s.highlight) for (const n of el.querySelectorAll(`.uasx-pane [data-ref="${CSS_ESC(h)}"]`)) n.classList.add("hl");
    }
    async function updateInspector() {
      const s = explorer.state;
      if (s.sel === inspected) return;
      inspected = s.sel;
      const d = s.sel ? await explorer.inspect(s.sel).catch(() => null) : null;
      if (inspected !== s.sel) return;
      const ctx = explorer.context({});
      fill($('[data-out="inspect"]'), inspector(d, { ...ctx, views: views() }));
    }
    function frame(/** @type {any} */ f) {
      const st = explorer.struct;
      if (!f || !st) return;
      const running = f.status === "RUNNING";
      for (const p of panes) if (!p.hidden) { movePlayheads(p, f.t); moveTimedRows(p, f.t, running); }
      const tr = $('[data-ctl="t"]');
      if (doc.activeElement !== tr) tr.value = String(f.t);
      tr.setAttribute("aria-valuetext", `${fmt.clock(f.t)} of ${fmt.clock(st.duration)}`);
      $('[data-out="clock"]').textContent = `${fmt.clock(f.t)} / ${fmt.clock(st.duration)}`;
      const play = $('[data-act="play"]');
      play.textContent = running ? "⏸" : "▶";
      play.setAttribute("aria-label", running ? "Pause" : "Play");
      const sum = $('[data-out="summary"]');
      sum.setAttribute("aria-live", running ? "off" : "polite");
      sum.textContent = summarize(f.view, st);
    }
    // rAF is paused in hidden or backgrounded documents (embedded panels, background tabs); a timer fallback keeps the
    // explorer painting there instead of leaving a render queued forever.
    let fallbackId = /** @type {any} */ (0), destroyed = false;
    const paint = () => {
      if (!rafId && !fallbackId) return;
      if (rafId && root.cancelAnimationFrame) root.cancelAnimationFrame(rafId);
      clearTimeout(fallbackId);
      rafId = 0; fallbackId = 0;
      if (destroyed) return;
      controls(); renderPanes(); updateInspector();
    };
    const schedule = () => { if (rafId || fallbackId || destroyed) return; rafId = raf(paint) || -1; fallbackId = setTimeout(paint, 120); };
    // Hiding is presentational: keyboard shortcuts and story steps keep working with any controls hidden.
    let baseControls = o.controls || null, warned = "", shown = resolveControls(null).on;
    // The details column opens only when it has something to show: a selection to inspect or the open track list.
    function side() {
      const open = (shown.inspector && !!explorer.state.sel) || (shown.tracks && !$("#uasx-tracks").hidden);
      const aside = $(".uasx-side");
      if (aside.classList.contains("uasx-open") === open) return;
      aside.classList.toggle("uasx-open", open);
      $(".uasx-main").classList.toggle("uasx-hasside", open);
      schedule();
    }
    function applyControls() {
      const { on, unknown } = resolveControls(baseControls, explorer.steps[explorer.index]?.controls);
      shown = on;
      if (unknown.length && unknown.join() !== warned) { warned = unknown.join(); root.console?.warn?.(`UAS explorer: unknown controls ${warned} (known: ${Object.keys(CONTROL_ALIASES).concat(CONTROLS).join(", ")})`); }
      for (const n of el.querySelectorAll("[data-group]")) n.classList.toggle("uasx-off", !on[/** @type {any} */ (n).dataset.group]);
      separators();
      side();
    }
    // Separators show only between visible groups (Return to story is also hidden until the audience explores);
    // a bar or transport row with nothing to show collapses.
    function separators() {
      for (const box of [$(".uasx-bar"), $(".uasx-transport")]) {
        let seen = false, sep = /** @type {any} */ (null);
        for (const c of box.children) {
          if (c.classList.contains("uasx-sep")) { c.classList.add("uasx-off"); if (seen) sep = c; continue; }
          if (!c.dataset.group || c.classList.contains("uasx-off") || c.hidden) continue;
          if (sep) { sep.classList.remove("uasx-off"); sep = null; }
          seen = true;
        }
        box.classList.toggle("uasx-off", !seen);
      }
    }
    applyControls();
    const unsubs = [
      explorer.on("change", (/** @type {any} */ c) => {
        const only = c.changed.length && c.changed.every((/** @type {string} */ k) => k === "t" || k === "speed");
        if (only) { if (c.changed.includes("speed")) $('[data-ctl="speed"]').value = String(explorer.state.speed); return; }
        side();
        if (c.changed.length === 1 && c.changed[0] === "sel") { markSelection(); updateInspector(); controls(); return; }
        schedule();
      }),
      explorer.on("frame", (/** @type {any} */ f) => frame(f)),
      explorer.on("ready", () => schedule()),
      explorer.on("story", () => { applyControls(); schedule(); }),
    ];
    // interactions
    const setUser = (/** @type {any} */ p) => explorer.set(p, { source: "user" });
    const zoom = (/** @type {number} */ k, /** @type {number|undefined} */ around) => {
      const st = explorer.struct; if (!st) return;
      const [a, b] = explorer.state.range || [0, st.duration];
      const c = around ?? clamp(explorer.state.t, a, b);
      const span = clamp((b - a) * k, 500, st.duration);
      if (span >= st.duration) return setUser({ range: null });
      let a2 = c - (c - a) * (span / (b - a));
      a2 = clamp(a2, 0, st.duration - span);
      setUser({ range: [a2, a2 + span] });
    };
    function onClick(/** @type {MouseEvent} */ ev) {
      const t = /** @type {any} */ (ev.target);
      const mode = t.closest("[data-mode]");
      if (mode) { setUser({ mode: mode.dataset.mode, split: explorer.state.split === mode.dataset.mode ? "" : explorer.state.split }); return; }
      const r = t.closest("[data-ref]");
      if (r) { explorer.select(r.dataset.ref, { seek: ev.detail === 2 || ev.altKey }); return; }
      const z = t.closest("[data-zoom]");
      if (z) { const [a, b] = z.dataset.zoom.split(",").map(Number); setUser({ range: [a, Math.max(b, a + 500)] }); return; }
      const sess = t.closest("[data-session]");
      if (sess) { setUser({ session: sess.dataset.session }); return; }
      const ta = t.closest("[data-track-act]");
      if (ta) {
        const i = +ta.dataset.i, tracks = explorer.state.tracks.map((/** @type {any} */ x) => ({ ...x }));
        const a = ta.dataset.trackAct;
        if (a === "up" && i > 0) [tracks[i - 1], tracks[i]] = [tracks[i], tracks[i - 1]];
        if (a === "down" && i < tracks.length - 1) [tracks[i + 1], tracks[i]] = [tracks[i], tracks[i + 1]];
        if (a === "more") tracks[i].weight = Math.min(4, tracks[i].weight * 1.5);
        if (a === "less") tracks[i].weight = Math.max(0.5, tracks[i].weight / 1.5);
        if (a === "expand") tracks[i].expanded = !tracks[i].expanded;
        setUser({ tracks });
        return;
      }
      const act = t.closest("[data-act]");
      if (!act) return;
      const id = act.dataset.act;
      if (id === "play") { explorer.dirty = true; explorer.toggle(); }
      else if (id === "step") explorer.stepForward();
      else if (id === "back") explorer.stepBack();
      else if (id === "reset") { explorer.pause(); setUser({ t: explorer.state.range?.[0] || 0 }); }
      else if (id === "zoom-in") zoom(0.5);
      else if (id === "zoom-out") zoom(2);
      else if (id === "zoom-fit") setUser({ range: null });
      else if (id === "parent") { const s = explorer.struct?.sessions.find((/** @type {any} */ x) => x.id === explorer.state.session); setUser({ session: s?.parent || "" }); }
      else if (id === "tracks") { const box = $("#uasx-tracks"); box.hidden = !box.hidden; act.setAttribute("aria-expanded", String(!box.hidden)); side(); }
      else if (id === "close-side") { $("#uasx-tracks").hidden = true; $('[data-act="tracks"]').setAttribute("aria-expanded", "false"); if (explorer.state.sel) explorer.select(null); else side(); }
      else if (id === "fullscreen") fullscreen(!fs);
      else if (id === "story") { explorer.returnToStory(); }
      else if (id === "link") {
        const v = explorer.link();
        o.onLink?.(v);
        const url = root.location ? `${root.location.href.split("#")[0]}${hashParam.set(root.location.hash, v)}` : v;
        root.navigator?.clipboard?.writeText(url).catch(noop);
        act.textContent = "Copied";
        setTimeout(() => { act.textContent = "Link"; }, 1200);
      } else if (id === "collapse") {
        const sid = act.dataset.id, c = new Set(explorer.state.collapsed);
        if (c.has(sid)) c.delete(sid); else c.add(sid);
        setUser({ collapsed: [...c] });
      } else if (id === "compare") {
        const sid = act.dataset.id, c = new Set(explorer.state.compare);
        if (c.has(sid)) c.delete(sid); else c.add(sid);
        setUser({ compare: [...c] });
      } else if (id === "layout") setUser({ layout: act.dataset.layout });
      else if (id === "dim") { const d = new Set(explorer.state.dims); if (d.has(act.dataset.dim)) d.delete(act.dataset.dim); else d.add(act.dataset.dim); setUser({ dims: [...d] }); }
      else if (id === "filter") setUser({ filter: { [act.dataset.key]: act.dataset.value } });
    }
    function onChange(/** @type {Event} */ ev) {
      const t = /** @type {any} */ (ev.target);
      if (t.dataset.track) {
        setUser({ tracks: explorer.state.tracks.map((/** @type {any} */ x) => (x.id === t.dataset.track ? { ...x, on: t.checked } : x)) });
        return;
      }
      const c = t.dataset.ctl;
      if (c === "split") setUser({ split: t.value });
      else if (c === "session") setUser({ session: t.value });
      else if (c === "cat" || c === "model" || c === "tool") setUser({ filter: { [c]: t.value } });
      else if (c === "speed") setUser({ speed: Number(t.value) });
    }
    let typing = /** @type {any} */ (0);
    function onInput(/** @type {Event} */ ev) {
      const t = /** @type {any} */ (ev.target);
      if (t.dataset.ctl === "t") { explorer.pause(); setUser({ t: Number(t.value) }); }
      if (t.dataset.ctl === "text") { clearTimeout(typing); typing = setTimeout(() => setUser({ filter: { text: t.value } }), 250); }
    }
    function focusables(/** @type {Element} */ scope) { return /** @type {HTMLElement[]} */ ([...scope.querySelectorAll("[data-ref][tabindex]")]); }
    function onKey(/** @type {KeyboardEvent} */ ev) {
      const t = /** @type {any} */ (ev.target);
      const field = t.matches("input, select, textarea");
      const k = ev.key;
      if (k === "Escape" && fs && !doc.fullscreenElement) { fullscreen(false); ev.stopPropagation(); ev.preventDefault(); return; }
      if (k === "Escape") { if (doc.activeElement && el.contains(doc.activeElement)) { /** @type {any} */ (doc.activeElement).blur(); ev.stopPropagation(); ev.preventDefault(); } return; }
      if (field) { ev.stopPropagation(); return; } // typing in a control never drives the deck
      const lane = t.closest("[data-lane]"), item = t.closest("[data-ref][tabindex]"), tree = t.closest('[role="treeitem"]');
      let handled = true;
      if ((k === "Enter" || k === " ") && (item || tree)) explorer.select((item || tree).dataset.ref, { seek: ev.shiftKey });
      else if ((k === "ArrowRight" || k === "ArrowLeft" || k === "Home" || k === "End") && (lane || item)) {
        const box = item?.closest("[data-lane]") || lane || item.closest(".uasx-pane");
        const xs = focusables(box);
        if (!xs.length) handled = false;
        else {
          const i = item ? xs.indexOf(item) : -1;
          const n = k === "Home" ? 0 : k === "End" ? xs.length - 1 : clamp(i + (k === "ArrowRight" ? 1 : -1), 0, xs.length - 1);
          xs[n].focus();
          explorer.select(xs[n].dataset.ref);
        }
      } else if ((k === "ArrowDown" || k === "ArrowUp") && (lane || item || tree)) {
        const sel = tree ? '[role="treeitem"]' : "[data-lane]";
        const cur = tree || lane || item.closest("[data-lane]");
        const xs = /** @type {HTMLElement[]} */ ([...el.querySelectorAll(`.uasx-pane ${sel}`)]);
        const i = xs.indexOf(cur);
        const n = xs[clamp(i + (k === "ArrowDown" ? 1 : -1), 0, xs.length - 1)];
        if (n) n.focus(); else handled = false;
      } else if (k === "," || k === "<") explorer.stepBack();
      else if (k === "." || k === ">") explorer.stepForward();
      else if (k === "p" || k === "k") { explorer.dirty = true; explorer.toggle(); }
      else if (k === "-" || k === "_") zoom(2);
      else if (k === "=" || k === "+") zoom(0.5);
      else if (k === "0") setUser({ range: null });
      else if (k === "[" || k === "]") {
        const vs = views(), i = vs.findIndex(m => m.id === explorer.state.mode);
        setUser({ mode: vs[(i + (k === "]" ? 1 : vs.length - 1)) % vs.length].id });
      } else if (k === "Backspace") { const s = explorer.struct?.sessions.find((/** @type {any} */ x) => x.id === explorer.state.session); if (s) setUser({ session: s.parent || "" }); }
      else if (k === "r" && explorer.dirty) explorer.returnToStory();
      else if ((k === "f" || k === "F") && !ev.ctrlKey && !ev.metaKey && !ev.altKey) fullscreen(!fs);
      else handled = false;
      if (handled) { ev.stopPropagation(); ev.preventDefault(); }
    }
    // wheel zoom and brushing on any time axis that declares data-brush
    function onWheel(/** @type {WheelEvent} */ ev) {
      const ax = /** @type {any} */ (ev.target).closest?.("svg")?.querySelector("[data-axis]");
      if (!ax || !ev.ctrlKey && !ev.altKey) return;
      ev.preventDefault();
      const svg = ax.ownerSVGElement, bb = svg.getBoundingClientRect();
      const r0 = +ax.dataset.r0, r1 = +ax.dataset.r1, p0 = +ax.dataset.p0, p1 = +ax.dataset.p1;
      const sx = svg.viewBox?.baseVal?.width ? svg.viewBox.baseVal.width / bb.width : 1;
      const at = r0 + (((ev.clientX - bb.left) * sx - p0) / (p1 - p0)) * (r1 - r0);
      zoom(ev.deltaY > 0 ? 1.4 : 1 / 1.4, clamp(at, r0, r1));
    }
    let brush = /** @type {any} */ (null);
    function svgX(/** @type {any} */ svg, /** @type {number} */ clientX) { const bb = svg.getBoundingClientRect(); const sx = svg.viewBox?.baseVal?.width ? svg.viewBox.baseVal.width / bb.width : 1; return (clientX - bb.left) * sx; }
    function onDown(/** @type {PointerEvent} */ ev) {
      const b = /** @type {any} */ (ev.target).closest?.("[data-brush]");
      if (!b) return;
      const svg = b.ownerSVGElement, ax = svg.querySelector("[data-axis]");
      brush = { svg, ax, x0: svgX(svg, ev.clientX), rect: null };
      b.setPointerCapture?.(ev.pointerId);
    }
    function onMove(/** @type {PointerEvent} */ ev) {
      if (!brush) return;
      const x = svgX(brush.svg, ev.clientX);
      if (!brush.rect) { brush.rect = doc.createElementNS("http://www.w3.org/2000/svg", "rect"); brush.rect.setAttribute("class", "brush"); brush.rect.setAttribute("y", "0"); brush.rect.setAttribute("height", brush.ax.dataset.q1); brush.svg.appendChild(brush.rect); }
      brush.rect.setAttribute("x", String(Math.min(x, brush.x0))); brush.rect.setAttribute("width", String(Math.abs(x - brush.x0)));
    }
    function onUp(/** @type {PointerEvent} */ ev) {
      if (!brush) return;
      const { ax, x0 } = brush, x1 = svgX(brush.svg, ev.clientX);
      brush.rect?.remove();
      brush = null;
      const r0 = +ax.dataset.r0, r1 = +ax.dataset.r1, p0 = +ax.dataset.p0, p1 = +ax.dataset.p1;
      const T = (/** @type {number} */ x) => r0 + ((x - p0) / (p1 - p0)) * (r1 - r0);
      if (Math.abs(x1 - x0) < 4) { explorer.pause(); setUser({ t: clamp(T(x1), 0, explorer.struct.duration) }); return; }
      const a = clamp(T(Math.min(x0, x1)), 0, explorer.struct.duration), b2 = clamp(T(Math.max(x0, x1)), 0, explorer.struct.duration);
      if (b2 - a > 200) setUser({ range: [a, b2] });
    }
    el.addEventListener("click", onClick);
    el.addEventListener("change", onChange);
    el.addEventListener("input", onInput);
    el.addEventListener("keydown", onKey);
    el.addEventListener("wheel", onWheel, { passive: false });
    el.addEventListener("pointerdown", onDown);
    el.addEventListener("pointermove", onMove);
    el.addEventListener("pointerup", onUp);
    // Full screen: the deck scales slides with a transform, so the explorer moves into a fixed overlay on <body> (and asks
    // the browser for native full screen when allowed). Leaving restores it to its slide; the replay engine is untouched.
    let fs = /** @type {any} */ (null);
    const onFsChange = () => { if (fs?.native && doc.fullscreenElement !== fs.overlay) fullscreen(false); };
    const onFsKey = (/** @type {KeyboardEvent} */ ev) => { if (ev.key === "Escape" && fs) { ev.stopPropagation(); ev.preventDefault(); fullscreen(false); } };
    function fullscreen(/** @type {boolean} */ on = !fs) {
      if (!!on === !!fs || destroyed && on) return !!fs;
      const btn = $('[data-act="fullscreen"]');
      if (on) {
        const cs = root.getComputedStyle?.(el), overlay = doc.createElement("div"), mark = doc.createComment("uasx");
        overlay.className = "uasx-fs";
        overlay.setAttribute("role", "dialog"); overlay.setAttribute("aria-modal", "true"); overlay.setAttribute("aria-label", el.getAttribute("aria-label") || "UAS explorer");
        if (cs) {
          overlay.style.color = cs.color;
          for (const v of ["--sans", "--mono", "--display"]) { const x = cs.getPropertyValue(v); if (x) overlay.style.setProperty(v, x); }
          // the nearest fully opaque ancestor background, so the overlay matches the deck skin
          for (let n = /** @type {any} */ (el); n && n.nodeType === 1; n = n.parentElement) {
            const bg = root.getComputedStyle(n).backgroundColor;
            if (/^rgb\(/.test(bg || "")) { overlay.style.background = bg; break; }
          }
        }
        el.before(mark);
        overlay.appendChild(el);
        doc.body.appendChild(overlay);
        fs = { overlay, mark, focus: doc.activeElement, native: false };
        doc.addEventListener("keydown", onFsKey, true);
        doc.addEventListener("fullscreenchange", onFsChange);
        const req = overlay.requestFullscreen?.();
        if (req?.then) req.then(() => { if (fs?.overlay === overlay) fs.native = true; }, noop);
        btn.focus?.();
      } else {
        const { overlay, mark, focus } = fs;
        fs = null;
        doc.removeEventListener("keydown", onFsKey, true);
        doc.removeEventListener("fullscreenchange", onFsChange);
        if (doc.fullscreenElement === overlay) doc.exitFullscreen?.()?.catch?.(noop);
        if (mark.parentNode) mark.replaceWith(el); else overlay.removeChild(el);
        overlay.remove();
        if (focus && el.contains(focus)) focus.focus?.();
      }
      el.classList.toggle("uasx-isfs", !!fs);
      btn.setAttribute("aria-pressed", String(!!fs));
      btn.setAttribute("aria-label", fs ? "Exit full screen" : "Full screen");
      btn.title = fs ? "Exit full screen (f or Escape)" : "Full screen (f); Escape exits";
      schedule();
      return !!fs;
    }
    let ro = /** @type {any} */ (null);
    if (root.ResizeObserver) {
      let w = 0, h = 0;
      ro = new root.ResizeObserver(() => { const nw = panes[0].clientWidth, nh = panes[0].clientHeight; if (Math.abs(nw - w) > 8 || Math.abs(nh - h) > 8) { w = nw; h = nh; schedule(); } });
      ro.observe(el);
    }
    schedule();
    return {
      el, explorer, render: schedule,
      /** Replaces the slide-level control visibility (the current story step's `controls` still apply on top). */
      controls(/** @type {Record<string, boolean>|null} */ c) { baseControls = c || null; applyControls(); schedule(); },
      /** Enters (true), leaves (false) or toggles (no argument) the full-screen overlay; returns whether it is on. */
      fullscreen(/** @type {boolean|undefined} */ on) { return fullscreen(on === undefined ? !fs : on); },
      get isFullscreen() { return !!fs; },
      destroy() {
        fullscreen(false);
        destroyed = true;
        if (rafId > 0 && root.cancelAnimationFrame) root.cancelAnimationFrame(rafId);
        clearTimeout(fallbackId); rafId = 0; fallbackId = 0;
        for (const u of unsubs) u();
        ro?.disconnect();
        for (const p of panes) if (p.dataset.mod) getModule(p.dataset.mod, "view")?.dispose?.(p);
        el.removeEventListener("click", onClick); el.removeEventListener("change", onChange); el.removeEventListener("input", onInput);
        el.removeEventListener("keydown", onKey); el.removeEventListener("wheel", onWheel);
        el.removeEventListener("pointerdown", onDown); el.removeEventListener("pointermove", onMove); el.removeEventListener("pointerup", onUp);
        fill(el, []);
      },
    };
  }
  const CSS_ESC = (/** @type {string} */ s) => (root.CSS?.escape ? root.CSS.escape(s) : String(s).replace(/["\\]/g, "\\$&"));

  /**
   * A Cracktro slide hosting one explorer over one or more related recordings. The replay worker (engine/uas.js inside
   * a CracktroSim worker) is created on enter and closed on leave; the DOM, the navigation state and the story position
   * persist, so returning to the slide restores the same view. Story steps are the slide's in-slide steps (→ / ←);
   * `&uas=` in the URL restores any explored configuration. With `embed: true` the element is a plain, unpadded `div`
   * for mounting inside another slide (the runtime hides any nested `.slide` that is not the active one).
   * @param {{ id?: string, group?: string, title?: string, notes?: string, reading?: any, sources: string[], names?: string[], align?: "absolute"|"start", base?: string, model?: string, initial?: any, story?: any[], className?: string, header?: string, embed?: boolean, link?: string|null, controls?: Record<string, boolean> }} o
   */
  function slide(o) {
    const doc = root.document;
    const Sim = root.CracktroSim;
    if (!Sim?.attach) throw new Error("CracktroUASExplorer.slide needs engine/sim.js (window.CracktroSim)");
    const base = o.base || root.location?.href || "";
    const model = o.model || root.CracktroUAS?.SELF_URL;
    if (!model) throw new Error("CracktroUASExplorer.slide: load engine/uas.js first or pass `model` (absolute URL of engine/uas.js)");
    const sources = o.sources.map(u => new URL(u, base).href);
    const el = doc.createElement(o.embed ? "div" : "section");
    el.className = `${o.embed ? "uasx-embed" : "slide uasx-slide"} ${o.className || ""}`.trim();
    el.style.cssText = `display:grid;grid-template-rows:auto 1fr;gap:10px;padding:${o.embed ? "0" : "64px 56px 40px"};box-sizing:border-box;height:100%;`;
    if (o.title) { const h = doc.createElement("h2"); h.textContent = o.title; h.style.cssText = "margin:0;font:700 44px/1.1 var(--display, var(--sans));"; el.appendChild(h); }
    const host = doc.createElement("div");
    host.style.cssText = "min-height:0;position:relative;";
    el.appendChild(host);
    const explorer = new Explorer({ initial: o.initial, story: o.story || [] });
    const ui = mount(host, explorer, { title: o.title, controls: o.controls });
    let active = false, linkTimer = /** @type {any} */ (0), pendingLink = /** @type {string|null} */ (null);
    // The deck rewrites the hash to `#<slide id>` when it opens a slide, so a slide that loads this script lazily
    // passes the `&uas=` value it captured at deck load as `link`; it applies on the first entry only.
    let initialLink = o.link ? String(o.link) : null;
    const writeLink = () => {
      if (!active || !root.history?.replaceState) return;
      clearTimeout(linkTimer);
      linkTimer = setTimeout(() => {
        if (!active) return;
        const h = hashParam.set(root.location.hash.replace(/&uas=[^&]*/g, ""), explorer.dirty || explorer.index > 0 ? explorer.link() : null);
        if (h !== root.location.hash) root.history.replaceState(root.history.state, "", h);
      }, 400);
    };
    explorer.on("change", writeLink);
    explorer.on("story", writeLink);
    const onHash = () => { if (!active) return; const v = hashParam.get(root.location.hash); if (v) { pendingLink = v; if (explorer.engine) { explorer.restore(v); pendingLink = null; } } writeLink(); };
    const s = /** @type {any} */ ({
      id: o.id, group: o.group || "uas", el, notes: o.notes, reading: o.reading, header: o.header,
      explorer, ui,
      enter() {
        active = true;
        pendingLink = hashParam.get(root.location?.hash || "") || initialLink;
        initialLink = null;
        root.addEventListener?.("hashchange", onHash, true);
      },
      leave() {
        active = false;
        clearTimeout(linkTimer);
        root.removeEventListener?.("hashchange", onHash, true);
        ui.fullscreen(false);
        explorer.detach();
      },
      onNext() { if (explorer.index < explorer.storyLength - 1) { explorer.next(); return true; } return false; },
      onPrev() { if (explorer.index > 0) { explorer.prev(); return true; } return false; },
      describe() { return explorer.caption() || undefined; },
    });
    // [done, total] → presses: a story of n steps consumes n - 1 presses before the deck moves on.
    if (o.story && o.story.length > 1) s.steps = () => [Math.max(0, explorer.index), explorer.storyLength - 1];
    return Sim.attach(s, {
      autostart: false,
      sims: { replay: { model, seed: 1, config: { sources, names: o.names || [], align: o.align || "absolute" } } },
      async ready(/** @type {any} */ sims) {
        const h = sims.replay;
        if (!h || h.status === "FAILED") { host.querySelector('[data-out="inspect"]').textContent = `The replay worker failed to start: ${h?.error?.message || "unknown error"}`; return; }
        await explorer.attach(simEngine(h));
        if (pendingLink) { const v = pendingLink; pendingLink = null; await explorer.restore(v); }
        writeLink();
      },
    });
  }

  /** Convenience: an explorer over a live engine mounted into `el` (no slide wiring). */
  function create(/** @type {HTMLElement} */ el, /** @type {{ engine: any, initial?: any, story?: any, title?: string, controls?: Record<string, boolean> }} */ o) {
    const explorer = new Explorer({ engine: o.engine, initial: o.initial, story: o.story });
    const ui = mount(el, explorer, { title: o.title, controls: o.controls });
    return { explorer, ui, ready: explorer.ready, async close() { ui.destroy(); await explorer.close(); } };
  }

  return {
    SELF_URL, CONTROLS, resolveControls, PALETTE, SHAPES, ZOOM, LAYOUTS, STATE_KEYS, REF_KINDS, COLLECTION_REF,
    dom, esc, fmt, clamp, scale, shape, treemap, packRows, detailed, zoomLevel, playhead, prov, summarize,
    ref, parseRef, itemRef, inspectArg,
    validate, register, unregister, getModule, modules,
    defaults, composeTracks, applyPatch, normalize, encodeState, decodeState, hashParam,
    stepPatch, findSession, resolveStory,
    localEngine, simEngine, Explorer, mount, inspector, slide, create, injectCss,
  };
});
