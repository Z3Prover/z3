/* Cracktro kinetic: a small, dependency-free code-storytelling engine (guide: kinetic.md; research: kinetic/research.md).
 *
 * A scene is declarative data: named panels (code, text, trace, diagram) and a list of beats. Each beat states what
 * changes; state is sticky, so a beat inherits everything earlier beats set. All beat states are resolved up front,
 * which makes playback deterministic: the DOM for beat i is a pure function of state i, wherever you arrive from.
 *
 * Every transition applies the final DOM first, then plays Web Animations from the previous look back to it
 * (FLIP). Cancelling an animation therefore lands on the final frame: cancel == finish, nothing leaks, and reduced
 * motion simply skips the animations. Each beat is choreographed in four phases built with the timeline helpers
 * (seq / par / stagger): exit, layout, enter, connect.
 *
 * Reused Cracktro infrastructure: CracktroDeck.ansi highlights code (agents colour code with ANSI SGR escapes),
 * CracktroDeck.reducedMotion() decides motion, and scene.slide() returns the standard slide hooks (enter, leave,
 * onNext, onPrev, steps, describe, remaining, still) so the deck owns navigation, step indicators and announcements.
 *
 * Browser: window.CracktroKinetic (classic script). Node: require() for the pure parts in tests.
 */
(function (root, factory) {
  const api = factory(root);
  if (typeof module === "object" && module.exports) module.exports = api;
  else root.CracktroKinetic = api;
})(typeof globalThis !== "undefined" ? globalThis : this, function (root) {
  "use strict";

  // ---------- easing and timing ----------
  const EASE = {
    standard: "cubic-bezier(.2,0,0,1)",
    enter: "cubic-bezier(0,0,.2,1)",
    exit: "cubic-bezier(.4,0,1,1)",
    emphasis: "cubic-bezier(.3,1.35,.6,1)",
    linear: "linear",
  };
  const ease = name => {
    if (name == null) return EASE.standard;
    if (EASE[name]) return EASE[name];
    if (typeof name === "string" && /^(cubic-bezier|steps|linear)\(/.test(name)) return name;
    throw new Error(`CracktroKinetic: unknown easing "${name}" (use ${Object.keys(EASE).join(", ")} or a cubic-bezier())`);
  };
  // Milliseconds. Backward navigation plays at `back` × these so stepping back feels like rewinding, not replaying.
  const TIMING = { move: 520, enter: 360, exit: 220, stagger: 50, type: 24, draw: 440, note: 380, transfer: 680, back: 0.45 };
  const timing = (over, scale = 1) => {
    const t = { ...TIMING, ...(over || {}) };
    for (const k of Object.keys(t)) if (k !== "back") t[k] = Math.round(t[k] * scale);
    return t;
  };

  // ---------- timelines ----------
  // A timeline is a tree of leaves ({ dur, ease?, run? }) composed with seq, par and stagger. compile() flattens it to
  // leaves with absolute start times; play() starts every leaf's Web Animations at once with matching delays, so the
  // whole timeline pauses, seeks and cancels as one.
  const group = (kind, items, gap = 0) => ({ kind, gap, items: items.flat(Infinity).filter(Boolean) });
  const seq = (...items) => group("seq", items);
  const par = (...items) => group("par", items);
  const stagger = (gap, ...items) => group("stagger", items, gap);
  const wait = ms => ({ dur: ms });
  const tween = (run, dur, easing) => ({ run, dur, ease: easing });
  // A leaf that animates el from `from` keyframe(s) back to its current style (apply the end state first).
  const animate = (el, keyframes, dur, easing) =>
    tween(({ delay, duration, easing: e }) => (el && el.animate ? el.animate(keyframes, { delay, duration, easing: e, fill: "backwards" }) : null), dur, easing);
  function compile(node, at = 0) {
    if (!node) return { dur: 0, leaves: [] };
    if (!node.kind) return { dur: Math.max(0, node.dur || 0), leaves: [{ ...node, at }] };
    const leaves = [];
    let dur = 0;
    node.items.forEach((item, i) => {
      const start = node.kind === "seq" ? at + dur : node.kind === "stagger" ? at + i * node.gap : at;
      const c = compile(item, start);
      leaves.push(...c.leaves);
      dur = node.kind === "seq" ? dur + c.dur : Math.max(dur, start - at + c.dur);
    });
    return { dur, leaves };
  }
  // A Playback owns the animations of one timeline. Reduced motion starts none: the end state is already applied.
  function play(node, { reduced = false } = {}) {
    const { dur, leaves } = compile(node);
    const anims = [];
    if (!reduced)
      for (const l of leaves) {
        if (!l.run) continue;
        const out = l.run({ delay: l.at, duration: Math.max(1, l.dur), easing: ease(l.ease) });
        for (const a of [].concat(out || [])) if (a) anims.push(a);
      }
    let paused = false;
    const time = () => anims.reduce((t, a) => Math.max(t, Number(a.currentTime) || 0), 0);
    const live = () => anims.some(a => a.playState === "running" || a.playState === "paused");
    return {
      dur: reduced ? 0 : dur,
      anims,
      time,
      get paused() { return paused; },
      pause() { paused = true; anims.forEach(a => a.playState !== "finished" && a.pause()); },
      resume() { paused = false; anims.forEach(a => a.playState === "paused" && a.play()); },
      seek(t) { anims.forEach(a => { a.currentTime = Math.max(0, Math.min(t, a.effect?.getComputedTiming?.().endTime ?? t)); }); },
      cancel() { anims.forEach(a => a.cancel()); anims.length = 0; },
      remaining() { return paused || !live() ? 0 : Math.max(0, dur - time()); },
      finished: Promise.all(anims.map(a => a.finished.catch(() => {}))),
    };
  }

  // ---------- pure helpers ----------
  const ANSI_ESC = /\x1b\[[0-?]*[ -/]*[@-~]|\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)?|\x1b[@-_]?/g;
  const strip = s => String(s ?? "").replace(ANSI_ESC, "");
  const splitLines = src => (Array.isArray(src) ? src.map(String) : String(src ?? "").replace(/\r\n?/g, "\n").replace(/\n$/, "").split("\n"));
  // "1-3,7" | 4 | [1, 2] | "all" -> sorted 1-based numbers within 1..n (null means every item).
  function parseRange(spec, n = Infinity) {
    if (spec == null || spec === "all" || spec === true) return null;
    if (spec === false || spec === "none") return [];
    const out = new Set();
    const add = (a, b = a) => {
      if (!Number.isInteger(a) || !Number.isInteger(b) || a < 1 || b < a) throw new Error(`CracktroKinetic: bad line range ${JSON.stringify(spec)}`);
      for (let i = a; i <= Math.min(b, n); i++) out.add(i);
    };
    for (const part of Array.isArray(spec) ? spec : String(spec).split(",")) {
      if (typeof part === "number") { add(part); continue; }
      const m = /^\s*(\d+)\s*(?:-\s*(\d+)\s*)?$/.exec(String(part));
      if (!m) throw new Error(`CracktroKinetic: bad line range ${JSON.stringify(spec)} (use "3", "2-5" or "1-3,7")`);
      add(+m[1], m[2] ? +m[2] : +m[1]);
    }
    return [...out].sort((a, b) => a - b);
  }
  // Line diff (longest common subsequence after trimming the shared head and tail): ops keep/add/del with indices.
  function diffLines(a, b) {
    let s = 0, ea = a.length, eb = b.length;
    while (s < ea && s < eb && a[s] === b[s]) s++;
    while (ea > s && eb > s && a[ea - 1] === b[eb - 1]) ea--, eb--;
    const n = ea - s, m = eb - s, L = Array.from({ length: n + 1 }, () => new Uint32Array(m + 1));
    for (let i = n - 1; i >= 0; i--) for (let j = m - 1; j >= 0; j--) L[i][j] = a[s + i] === b[s + j] ? L[i + 1][j + 1] + 1 : Math.max(L[i + 1][j], L[i][j + 1]);
    const ops = [];
    for (let i = 0; i < s; i++) ops.push({ op: "keep", a: i, b: i });
    let i = 0, j = 0;
    while (i < n || j < m) {
      if (i < n && j < m && a[s + i] === b[s + j]) ops.push({ op: "keep", a: s + i++, b: s + j++ });
      else if (j < m && (i >= n || L[i][j + 1] >= L[i + 1][j])) ops.push({ op: "add", b: s + j++ });
      else ops.push({ op: "del", a: s + i++ });
    }
    for (let k = 0; k < a.length - ea; k++) ops.push({ op: "keep", a: ea + k, b: eb + k });
    return ops;
  }
  // Stable identities for the next text: kept lines inherit their key, new lines get a fresh one from mint().
  function rekey(prevKeys, prevText, nextText, mint) {
    const keys = new Array(nextText.length);
    for (const o of diffLines(prevText, nextText)) if (o.op === "keep") keys[o.b] = prevKeys[o.a];
    for (let i = 0; i < keys.length; i++) if (keys[i] == null) keys[i] = mint();
    return keys;
  }
  // Layout spec -> columns of stacks: "a" | ["a", "b"] | ["a", ["b", "c"]] | { cols: [...], sizes: [2, 1] };
  // a column may also be { stack: ["b", "c"], sizes: [1, 2] }.
  function normLayout(spec) {
    if (spec == null) return null;
    const o = typeof spec === "string" || Array.isArray(spec) ? { cols: [].concat(spec) } : spec;
    if (!o || !Array.isArray(o.cols) || !o.cols.length) throw new Error(`CracktroKinetic: bad layout ${JSON.stringify(spec)} (use "id", ["a", "b"] or { cols, sizes })`);
    const cols = o.cols.map(c => {
      const st = typeof c === "string" ? { stack: [c] } : Array.isArray(c) ? { stack: c } : c;
      if (!st || !Array.isArray(st.stack) || !st.stack.length || st.stack.some(id => typeof id !== "string")) throw new Error(`CracktroKinetic: bad layout column ${JSON.stringify(c)}`);
      return { stack: st.stack.slice(), sizes: st.sizes || st.stack.map(() => 1) };
    });
    const sizes = o.sizes || cols.map(() => 1);
    if (sizes.length !== cols.length || sizes.some(v => !(v > 0))) throw new Error(`CracktroKinetic: layout sizes ${JSON.stringify(sizes)} must be one positive weight per column`);
    return { cols, sizes };
  }
  const layoutIds = spec => (spec ? normLayout(spec).cols.flatMap(c => c.stack) : []);
  // Solve a layout to rects { id: { x, y, w, h } } in a w × h box. Portrait boxes stack columns as rows.
  function solveLayout(spec, w, h, { gap = 28, portrait = h > w * 1.05 } = {}) {
    const L = normLayout(spec), out = {};
    if (!L) return out;
    const split = (len, weights) => {
      const free = Math.max(0, len - gap * (weights.length - 1)), sum = weights.reduce((a, b) => a + b, 0);
      let at = 0;
      return weights.map(v => { const size = (free * v) / sum, r = [at, size]; at += size + gap; return r; });
    };
    split(portrait ? h : w, L.sizes).forEach(([a, size], i) => {
      const col = L.cols[i];
      split(portrait ? w : h, col.sizes).forEach(([b, len], j) => {
        out[col.stack[j]] = portrait ? { x: b, y: a, w: len, h: size } : { x: a, y: b, w: size, h: len };
      });
    });
    for (const r of Object.values(out)) for (const k of ["x", "y", "w", "h"]) r[k] = Math.round(r[k]);
    return out;
  }
  // "panel", "panel:12", "panel:3-5", "panel:/regex/", "panel:nodeId".
  function parseAnchor(a) {
    const m = /^([\w-]+)(?::(.+))?$/.exec(String(a ?? ""));
    if (!m) throw new Error(`CracktroKinetic: bad anchor ${JSON.stringify(a)} (use "panel", "panel:4", "panel:2-5", "panel:/text/" or "panel:node")`);
    const [, panel, sel] = m;
    if (sel == null) return { panel };
    if (/^\d+(-\d+)?$/.test(sel)) { const [x, y = x] = sel.split("-").map(Number); return { panel, lines: [x, y] }; }
    const re = /^\/(.+)\/$/.exec(sel);
    if (re) return { panel, match: re[1] };
    return { panel, node: sel };
  }
  // A connector between two rects: a cubic leaving the side of `a` that faces `b`; the end stops short for the head.
  function route(a, b, { inset = 10 } = {}) {
    const ac = { x: a.x + a.w / 2, y: a.y + a.h / 2 }, bc = { x: b.x + b.w / 2, y: b.y + b.h / 2 };
    let p0, p1, d0, d1;
    if (b.x >= a.x + a.w - 4) (p0 = { x: a.x + a.w, y: ac.y }), (p1 = { x: b.x - inset, y: bc.y }), (d0 = [1, 0]), (d1 = [-1, 0]);
    else if (b.x + b.w <= a.x + 4) (p0 = { x: a.x, y: ac.y }), (p1 = { x: b.x + b.w + inset, y: bc.y }), (d0 = [-1, 0]), (d1 = [1, 0]);
    else if (bc.y >= ac.y) (p0 = { x: ac.x, y: a.y + a.h }), (p1 = { x: bc.x, y: b.y - inset }), (d0 = [0, 1]), (d1 = [0, -1]);
    else (p0 = { x: ac.x, y: a.y }), (p1 = { x: bc.x, y: b.y + b.h + inset }), (d0 = [0, -1]), (d1 = [0, 1]);
    const k = Math.max(40, Math.hypot(p1.x - p0.x, p1.y - p0.y) * 0.4);
    const c0 = { x: p0.x + d0[0] * k, y: p0.y + d0[1] * k }, c1 = { x: p1.x + d1[0] * k, y: p1.y + d1[1] * k };
    const r = n => Math.round(n * 10) / 10;
    const mid = { x: r((p0.x + 3 * c0.x + 3 * c1.x + p1.x) / 8), y: r((p0.y + 3 * c0.y + 3 * c1.y + p1.y) / 8) };
    return { d: `M${r(p0.x)} ${r(p0.y)}C${r(c0.x)} ${r(c0.y)} ${r(c1.x)} ${r(c1.y)} ${r(p1.x)} ${r(p1.y)}`, start: p0, end: p1, mid };
  }
  // Place a note of size { w, h } beside rect r inside W × H, on `side` when it fits, else the first side that does.
  function placeNote(r, size, W, H, side = "auto", gap = 22) {
    const at = {
      right: { x: r.x + r.w + gap, y: r.y + r.h / 2 - size.h / 2 },
      left: { x: r.x - gap - size.w, y: r.y + r.h / 2 - size.h / 2 },
      below: { x: r.x + r.w / 2 - size.w / 2, y: r.y + r.h + gap },
      above: { x: r.x + r.w / 2 - size.w / 2, y: r.y - gap - size.h },
    };
    const fits = p => p.x >= 0 && p.y >= 0 && p.x + size.w <= W && p.y + size.h <= H;
    const order = side !== "auto" && at[side] ? [side, "right", "left", "below", "above"] : ["right", "left", "below", "above"];
    const pick = order.find(s => fits(at[s])) || order[0];
    const p = at[pick];
    return { side: pick, x: Math.round(Math.max(0, Math.min(W - size.w, p.x))), y: Math.round(Math.max(0, Math.min(H - size.h, p.y))) };
  }

  // ---------- scene description ----------
  const KINDS = ["code", "text", "trace", "diagram"];
  const code = (o = {}) => ({ kind: "code", ...(typeof o === "string" ? { src: o } : o) });
  const text = (o = {}) => ({ kind: "text", ...(typeof o === "string" || Array.isArray(o) ? { items: o } : o) });
  const trace = (o = {}) => ({ kind: "trace", ...(Array.isArray(o) ? { items: o } : o) });
  const diagram = (o = {}) => ({ kind: "diagram", ...o });
  const SCENE_KEYS = new Set(["layout", "links", "note", "transfer", "say", "timing"]);
  const PANEL_KEYS = {
    code: ["src", "show", "focus", "mark", "type", "scroll", "zoom", "title"],
    text: ["items", "show", "focus", "mark", "type", "scroll", "title"],
    trace: ["items", "show", "focus", "mark", "type", "scroll", "title"],
    diagram: ["show", "focus", "lit", "title"],
  };
  const TRANSIENT = new Set(["type"]);
  const asItems = (kind, v) => {
    if (kind === "code") return splitLines(v);
    const arr = Array.isArray(v) ? v : v == null ? [] : [v];
    return arr.map(x => (typeof x === "string" ? { text: x } : { ...x, text: String(x.text ?? "") }));
  };
  const itemKey = (kind, it) => (kind === "code" ? strip(it) : JSON.stringify([it.text, it.t ?? "", it.kind ?? ""]));

  // Resolve beats to complete, sticky states with stable line keys. Throws on authoring mistakes with the fix.
  function resolve(config) {
    if (!config || typeof config !== "object") throw new Error("CracktroKinetic.scene: pass { panels, beats }");
    const panels = config.panels || {};
    const ids = Object.keys(panels);
    if (!ids.length) throw new Error("CracktroKinetic.scene: add at least one panel");
    for (const id of ids) {
      if (SCENE_KEYS.has(id)) throw new Error(`CracktroKinetic.scene: panel id "${id}" is reserved`);
      if (!KINDS.includes(panels[id]?.kind)) throw new Error(`CracktroKinetic.scene: panel "${id}" needs a kind; build it with code(), text(), trace() or diagram()`);
    }
    const beats = config.beats && config.beats.length ? config.beats : [{}];
    let counter = 0;
    const mint = id => () => `${id}-${++counter}`;
    let prev = {
      layout: config.layout ?? ids,
      links: [],
      note: null,
      panels: Object.fromEntries(ids.map(id => {
        const p = panels[id], st = { title: p.title };
        if (p.kind === "code") st.src = splitLines(p.src);
        else if (p.kind !== "diagram") st.items = asItems(p.kind, p.items);
        for (const k of ["show", "focus", "mark", "scroll", "zoom", "lit"]) if (p[k] != null) st[k] = p[k];
        if (p.kind !== "diagram") { const list = p.kind === "code" ? st.src : st.items; st.keys = list.map(mint(id)); }
        return [id, st];
      })),
    };
    const anchorPanel = (a, where) => {
      const { panel } = parseAnchor(a);
      if (!panels[panel]) throw new Error(`CracktroKinetic.scene: ${where} anchor "${a}" names no panel (panels: ${ids.join(", ")})`);
    };
    return beats.map((beat, bi) => {
      const where = `beat ${bi + 1}`;
      for (const k of Object.keys(beat)) if (!SCENE_KEYS.has(k) && !panels[k]) throw new Error(`CracktroKinetic.scene: ${where} has unknown key "${k}" (panels: ${ids.join(", ")}; scene keys: ${[...SCENE_KEYS].join(", ")})`);
      const st = {
        layout: beat.layout !== undefined ? beat.layout : prev.layout,
        links: beat.links !== undefined ? [].concat(beat.links || []) : prev.links,
        note: beat.note !== undefined ? beat.note : prev.note,
        transfer: [].concat(beat.transfer || []),
        say: beat.say ?? "",
        timing: beat.timing || null,
        panels: {},
      };
      normLayout(st.layout);
      for (const id of layoutIds(st.layout)) if (!panels[id]) throw new Error(`CracktroKinetic.scene: ${where} layout names unknown panel "${id}"`);
      st.links.forEach(l => (anchorPanel(l.from, where), anchorPanel(l.to, where)));
      st.transfer.forEach(t => (anchorPanel(t.from, where), anchorPanel(t.to, where)));
      if (st.note) anchorPanel(st.note.at, where);
      for (const id of ids) {
        const kind = panels[id].kind, change = beat[id] || {}, was = prev.panels[id];
        for (const k of Object.keys(change)) if (!PANEL_KEYS[kind].includes(k)) throw new Error(`CracktroKinetic.scene: ${where} sets "${k}" on ${kind} panel "${id}" (allowed: ${PANEL_KEYS[kind].join(", ")})`);
        const next = { ...was };
        for (const k of Object.keys(was)) if (TRANSIENT.has(k)) delete next[k];
        Object.assign(next, change);
        if (kind === "code" && change.src !== undefined) {
          next.src = splitLines(change.src);
          next.keys = rekey(was.keys, was.src.map(strip), next.src.map(strip), mint(id));
        } else if (kind !== "code" && kind !== "diagram" && change.items !== undefined) {
          next.items = asItems(kind, change.items);
          next.keys = rekey(was.keys, was.items.map(x => itemKey(kind, x)), next.items.map(x => itemKey(kind, x)), mint(id));
        }
        st.panels[id] = next;
      }
      prev = st;
      return st;
    });
  }

  // ---------- presets: common choreographies as data ----------
  const say = s => (s ? { say: s } : {});
  const steps = (list, fn) => (list || []).map((s, i) => ({ ...fn(s, i), ...say(s.say) }));
  // Code runs; each step lights the stage it reaches and logs the runtime event it emits.
  function codeToExecution({ label, code: c, stages, edges, events = "Runtime events", steps: st, sizes = [3, 2] }) {
    const panels = { code: code(c), run: diagram({ title: "Execution", nodes: stages, edges, direction: "column" }) };
    const log = st?.some(s => s.event);
    if (log) panels.log = trace({ title: events, items: [] });
    const right = log ? ["run", "log"] : "run";
    const items = [];
    return {
      label, panels,
      beats: [
        { layout: "code", code: { focus: null }, run: { show: [] } },
        ...steps(st, s => {
          if (s.event) items.push(typeof s.event === "string" ? { text: s.event } : s.event);
          return {
            layout: { cols: ["code", right], sizes },
            code: { focus: s.lines, scroll: "auto" },
            run: { show: stagesUpTo(stages, s.stage), lit: [s.stage] },
            ...(log && { log: { items: items.slice(), focus: String(items.length) } }),
            transfer: [{ from: `code:${s.lines}`, to: `run:${s.stage}`, text: s.packet }],
            links: [],
          };
        }),
      ],
    };
  }
  const stagesUpTo = (nodes, id) => { const i = (nodes || []).findIndex(n => n.id === id); return (nodes || []).slice(0, i + 1).map(n => n.id); };
  // Code beside the architecture it builds: each step focuses lines and draws a link to the component they define.
  function codeToArchitecture({ label, code: c, nodes, edges, direction = "column", steps: st, sizes = [3, 2] }) {
    const shown = [];
    return {
      label,
      panels: { code: code(c), arch: diagram({ title: "Architecture", nodes, edges, direction }) },
      beats: [
        { layout: "code", arch: { show: [] } },
        ...steps(st, s => {
          for (const n of [].concat(s.node)) if (!shown.includes(n)) shown.push(n);
          return {
            layout: { cols: ["code", "arch"], sizes },
            code: { focus: s.lines, scroll: "auto" },
            arch: { show: shown.slice(), lit: [].concat(s.node) },
            links: [{ from: `code:${s.lines}`, to: `arch:${[].concat(s.node)[0]}`, label: s.label }],
          };
        }),
      ],
    };
  }
  // An input transformed into an output; steps link input lines to the output lines they become.
  function inputToOutput({ label, input, output, via = "", steps: st }) {
    return {
      label,
      panels: { input: code(input), output: code({ ...output, show: "none" }) },
      beats: [
        { layout: "input" },
        { layout: ["input", "output"], output: { show: "all", type: true }, transfer: [{ from: "input", to: "output", text: via }], ...say(`${input.title || "Input"} becomes ${output.title || "output"}.`) },
        ...steps(st, s => ({
          input: { focus: s.from, scroll: "auto" },
          output: { focus: s.to, scroll: "auto" },
          links: [{ from: `input:${s.from}`, to: `output:${s.to}`, label: s.label }],
        })),
      ],
    };
  }
  // One file morphing from its old to its new version, the changed lines marked; optional side-by-side comparison.
  function beforeToAfter({ label, title, before, after, say: s, compare = false }) {
    const a = splitLines(before), b = splitLines(after);
    const added = diffLines(a.map(strip), b.map(strip)).filter(o => o.op === "add").map(o => o.b + 1);
    const beats = [
      { layout: "file", ...say(`Before: ${title || "the original"}.`) },
      { file: { src: b, mark: added.join(",") || "none" }, ...say(s || `After: ${added.length} line${added.length === 1 ? "" : "s"} changed.`) },
    ];
    const panels = { file: code({ title, src: a }) };
    if (compare) {
      panels.old = code({ title: `${title || "file"} (before)`, src: a });
      beats.push({ layout: ["old", "file"], ...say("Side by side.") });
    }
    return { label, panels, beats };
  }
  // Code beside prose: each point focuses lines and reveals one explanation.
  function codeToExplanation({ label, code: c, points, sizes = [3, 2], title = "Why" }) {
    return {
      label,
      panels: { code: code(c), why: text({ title, items: (points || []).map(p => p.text) }) },
      beats: [
        { layout: "code" },
        ...steps(points, (p, i) => ({
          layout: { cols: ["code", "why"], sizes },
          code: { focus: p.lines, scroll: "auto" },
          why: { show: `1-${i + 1}`, focus: String(i + 1) },
          links: [{ from: `why:${i + 1}`, to: `code:${p.lines}` }],
        })),
      ],
    };
  }
  // Code stepping beside its execution trace: the focus follows the trace as each event appends.
  function codeToTrace({ label, code: c, trace: tr, sizes = [1, 1], title = "Trace" }) {
    const items = (tr || []).map(e => ({ t: e.t, kind: e.kind, text: e.text }));
    return {
      label,
      panels: { code: code(c), trace: trace({ title, items }) },
      beats: [
        { layout: { cols: ["code", "trace"], sizes }, trace: { show: "none" } },
        ...steps(tr, (e, i) => ({
          code: { focus: e.lines, scroll: "auto" },
          trace: { show: `1-${i + 1}`, focus: String(i + 1), scroll: "auto" },
          links: [{ from: `code:${e.lines}`, to: `trace:${i + 1}` }],
        })),
      ],
    };
  }
  const presets = { codeToExecution, codeToArchitecture, inputToOutput, beforeToAfter, codeToExplanation, codeToTrace };

  // ---------- DOM ----------
  const SVGNS = "http://www.w3.org/2000/svg";
  const doc = () => root.document;
  const mk = (tag, cls, attrs = {}, ...kids) => {
    const e = doc().createElement(tag);
    if (cls) e.className = cls;
    for (const [k, v] of Object.entries(attrs)) if (v != null && v !== false) e.setAttribute(k, v === true ? "" : String(v));
    for (const k of kids.flat()) if (k != null) e.append(k);
    return e;
  };
  const sv = (tag, attrs = {}) => {
    const e = doc().createElementNS(SVGNS, tag);
    for (const [k, v] of Object.entries(attrs)) if (v != null) e.setAttribute(k, String(v));
    return e;
  };
  const CSS = `
:where(.kn){position:relative;width:100%;height:100%;color:#e6edf3;font:400 28px/1.4 var(--sans,system-ui);--kn-accent:#4493f8;--kn-line:#3d444d;--kn-panel:#0d1117;--kn-dim:.3}
:where(.kn-panel){position:absolute;box-sizing:border-box;display:flex;flex-direction:column;overflow:hidden;color-scheme:dark;border:1px solid var(--kn-line);border-radius:16px;background:var(--kn-panel);color:#e6edf3}
:where(.kn-off){visibility:hidden}
:where(.kn-title){flex:none;padding:10px 22px;border-bottom:1px solid var(--kn-line);background:#151b23;color:#9198a1;font:600 20px/1.3 var(--mono,monospace);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
:where(.kn-view){position:relative;flex:1;min-height:0;overflow:hidden}
:where(.kn-list){position:relative;margin:0;padding:16px 0;list-style:none;transform-origin:0 0}
:where(.kn-code .kn-list){font:500 24px/1.5 var(--mono,monospace);tab-size:2}
:where(.kn-l){position:relative;display:block;padding:0 1.2ch;border-left:6px solid transparent;white-space:pre}
:where(.kn-l.kn-hide){display:none}
:where(.kn-t){display:inline-block}
:where(.kn-n){display:inline-block;min-width:2.5ch;margin-right:1.5ch;text-align:right;color:#6e7681;user-select:none}
:where(.kn-dim){opacity:var(--kn-dim)}
:where(.kn-mark){background:#4493f829;border-left-color:var(--kn-accent)}
:where(.kn-text .kn-list){padding:22px 28px}
:where(.kn-text .kn-l){padding:8px 0 8px 18px;white-space:normal;font:400 28px/1.4 var(--sans,system-ui)}
:where(.kn-trace .kn-list){font:500 21px/1.45 var(--mono,monospace)}
:where(.kn-trace .kn-l){display:grid;grid-template-columns:auto 12px 1fr;gap:14px;align-items:baseline;padding:5px 20px;white-space:normal}
:where(.kn-trace .kn-l.kn-hide){display:none}
:where(.kn-time){color:#6e7681}
:where(.kn-dot){width:12px;height:12px;border-radius:50%;background:var(--kn-k,#8b949e)}
:where(.kn-body){position:relative;flex:1;min-height:0}
:where(.kn-node){position:absolute;box-sizing:border-box;max-width:300px;padding:12px 20px;transform:translate(-50%,-50%);border:2px solid var(--kn-line);border-radius:14px;background:#161b22;text-align:center;font:600 24px/1.25 var(--sans,system-ui);white-space:nowrap}
:where(.kn-node small){display:block;margin-top:2px;color:#9198a1;font:400 17px/1.3 var(--mono,monospace)}
:where(.kn-lit){border-color:var(--kn-accent);box-shadow:0 0 0 5px #4493f833}
:where(.kn-svg){position:absolute;inset:0;width:100%;height:100%;overflow:visible;pointer-events:none}
:where(.kn-svg .kn-wire){fill:none;stroke:#6e7681;stroke-width:3}
:where(.kn-links .kn-wire){stroke:var(--kn-accent)}
:where(.kn-svg .kn-head){fill:none;stroke:transparent}
:where(.kn-svg marker path){fill:#6e7681}
:where(.kn-links marker path){fill:var(--kn-accent)}
:where(.kn-label){position:absolute;transform:translate(-50%,-50%);padding:4px 12px;border:1px solid var(--kn-accent);border-radius:999px;background:#0d1117;color:#e6edf3;font:500 19px/1.3 var(--mono,monospace);white-space:nowrap;pointer-events:none}
:where(.kn-note){position:absolute;box-sizing:border-box;max-width:440px;padding:14px 20px;border-radius:12px;background:#f0f6fc;color:#0d1117;font:500 24px/1.35 var(--sans,system-ui);box-shadow:0 10px 30px #0008}
:where(.kn-packet){position:absolute;z-index:3;max-width:520px;padding:6px 14px;overflow:hidden;border-radius:10px;background:var(--kn-accent);color:#fff;font:600 20px/1.3 var(--mono,monospace);white-space:pre;text-overflow:ellipsis;pointer-events:none}
:where(.kn-ghost){position:absolute;left:0;right:0;pointer-events:none}
@media (forced-colors:active){:where(.kn-panel,.kn-node,.kn-note,.kn-label){border:2px solid CanvasText}:where(.kn-mark,.kn-lit){outline:3px solid Highlight}}
`;
  function injectCss() {
    const d = doc();
    if (!d || d.getElementById("cracktro-kinetic-css")) return;
    const st = d.createElement("style");
    st.id = "cracktro-kinetic-css";
    st.textContent = CSS;
    d.head.appendChild(st);
  }
  const TRACE_KIND = { ok: "#3fb950", info: "#4493f8", warn: "#d29922", err: "#f85149", tool: "#bc8cff", agent: "#39c5cf" };
  // Highlighted line contents: the runtime's ansi() parses SGR escapes with state carried across lines.
  function codeRuns(src) {
    const ansi = root.CracktroDeck && root.CracktroDeck.ansi;
    if (!ansi) return src.map(l => [strip(l) || " "]);
    const pre = ansi(src.length ? src : [""]);
    return [...pre.children].map(l => [...l.childNodes]);
  }
  const offsetIn = (el, top) => {
    let x = 0, y = 0;
    for (let e = el; e && e !== top; e = e.offsetParent) (x += e.offsetLeft), (y += e.offsetTop);
    return { x, y };
  };
  const reducedMotion = () => {
    const D = root.CracktroDeck;
    if (D && typeof D.reducedMotion === "function") return !!D.reducedMotion();
    return !!(root.matchMedia && root.matchMedia("(prefers-reduced-motion: reduce)").matches);
  };
  let uid = 0;

  // ---------- scene ----------
  function scene(config, { reduced } = {}) {
    const states = resolve(config);
    const specs = config.panels;
    const ids = Object.keys(specs);
    const id = `kn${++uid}`;
    let el = null, cur = -1, pb = null, ro = null, auto = null;
    const ghosts = new Set();
    const views = {};
    const motion = () => !(reduced ?? reducedMotion());

    function build() {
      injectCss();
      el = mk("div", "kn", { role: "group", "aria-roledescription": "animated explanation", "aria-label": config.label || "Code story", "data-kinetic": id });
      for (const pid of ids) views[pid] = buildPanel(pid, specs[pid]);
      const head = (mid, cls) => {
        const svg = sv("svg", { class: `kn-svg ${cls}`, "aria-hidden": "true" });
        const defs = sv("defs"), mrk = sv("marker", { id: mid, viewBox: "0 0 10 10", refX: 8, refY: 5, markerWidth: 6, markerHeight: 6, orient: "auto" });
        mrk.append(sv("path", { d: "M0 0L10 5L0 10z" }));
        defs.append(mrk);
        svg.append(defs);
        return svg;
      };
      for (const pid of ids) if (specs[pid].kind === "diagram") views[pid].body.prepend((views[pid].svg = head(`${id}-${pid}-ah`, "kn-edges")));
      el.linkSvg = head(`${id}-ah`, "kn-links");
      el.labels = mk("div", "kn-labels", { "aria-hidden": "true" });
      el.note = mk("div", "kn-note kn-off", { role: "note" });
      el.append(...ids.map(pid => views[pid].el), el.linkSvg, el.labels, el.note);
      return el;
    }
    function buildPanel(pid, p) {
      const v = { kind: p.kind, lines: new Map(), nodes: new Map(), rect: null };
      v.title = mk("div", "kn-title", { "aria-hidden": "true" });
      if (p.kind === "diagram") {
        v.body = mk("div", "kn-body");
        v.list = mk("ul", "kn-list kn-nodes", { "aria-label": p.title || pid });
        v.list.style.cssText = "position:absolute;inset:0;padding:0;margin:0";
        v.body.append(v.list);
        (p.nodes || []).forEach((n, i) => {
          const node = mk("li", "kn-node", { "data-node": n.id }, n.label ?? n.id, n.sub ? mk("small", "", {}, n.sub) : null);
          const [cx, cy] = n.at || (p.direction === "row" ? [i, 0] : [0, i]);
          node.grid = [cx, cy];
          v.nodes.set(n.id, node);
          v.list.append(node);
        });
        const xs = [...v.nodes.values()].map(n => n.grid[0]), ys = [...v.nodes.values()].map(n => n.grid[1]);
        v.grid = [Math.max(0, ...xs) + 1, Math.max(0, ...ys) + 1];
        for (const node of v.nodes.values()) (node.style.left = `${((node.grid[0] + 0.5) / v.grid[0]) * 100}%`), (node.style.top = `${((node.grid[1] + 0.5) / v.grid[1]) * 100}%`);
        v.edges = (p.edges || []).map(e => (Array.isArray(e) ? { from: e[0], to: e[1], label: e[2] } : e));
        v.el = mk("figure", `kn-panel kn-${p.kind} kn-off`, { "data-panel": pid, "aria-label": p.title || pid, style: "margin:0" }, v.title, v.body);
      } else {
        v.view = mk("div", "kn-view");
        v.list = mk(p.kind === "code" ? "pre" : p.kind === "trace" ? "ol" : "ul", "kn-list", { tabindex: p.kind === "code" ? 0 : null });
        v.view.append(v.list);
        v.el = mk("section", `kn-panel kn-${p.kind} kn-off`, { "data-panel": pid, "aria-label": p.title || pid }, v.title, v.view);
      }
      return v;
    }

    // Line/item elements keyed by identity; content refreshes when the text under a key changes.
    function syncList(pid, st) {
      const v = views[pid], spec = specs[pid];
      const list = spec.kind === "code" ? st.src : st.items;
      const runs = spec.kind === "code" ? codeRuns(st.src) : null;
      const keep = new Set(st.keys);
      for (const [k, line] of v.lines) if (!keep.has(k)) (line.remove(), v.lines.delete(k));
      const show = parseRange(st.show, list.length), focus = parseRange(st.focus, list.length), mark = parseRange(st.mark, list.length);
      st.keys.forEach((k, i) => {
        let line = v.lines.get(k);
        const sig = spec.kind === "code" ? list[i] : itemKey(spec.kind, list[i]);
        if (!line) (line = mk(spec.kind === "code" ? "span" : "li", "kn-l", { "data-key": k })), v.lines.set(k, line);
        if (line.sig !== sig) {
          line.sig = sig;
          line.replaceChildren();
          if (spec.kind === "code") line.append(spec.numbers ? mk("span", "kn-n", { "aria-hidden": "true" }) : "", mk("span", "kn-t", {}, ...runs[i]));
          else if (spec.kind === "trace") {
            const it = list[i];
            line.append(mk("span", "kn-time", {}, it.t ?? ""), mk("span", "kn-dot", { "aria-hidden": "true", style: `--kn-k:${TRACE_KIND[it.kind] || TRACE_KIND.info}` }), mk("span", "kn-t", {}, it.text));
          } else line.append(mk("span", "kn-t", {}, list[i].text));
        }
        if (spec.numbers && line.firstChild?.className === "kn-n") line.firstChild.textContent = String(i + 1);
        line.dataset.line = String(i + 1);
        line.classList.toggle("kn-hide", !!show && !show.includes(i + 1));
        line.classList.toggle("kn-dim", !!focus && !focus.includes(i + 1));
        line.classList.toggle("kn-mark", !!mark && mark.includes(i + 1));
        if (v.list.children[i] !== line) v.list.insertBefore(line, v.list.children[i] || null);
      });
      const vis = (show || list.map((_, i) => i + 1));
      v.list.setAttribute("aria-label", `${st.title || spec.title || pid}${vis.length ? `, ${spec.kind === "code" ? "lines" : "items"} ${vis[0]}-${vis[vis.length - 1]}` : ", empty"}`);
    }
    function syncDiagram(pid, st) {
      const v = views[pid], show = st.show == null || st.show === "all" ? null : [].concat(st.show);
      const focus = st.focus == null ? null : [].concat(st.focus), lit = [].concat(st.lit || []);
      for (const [nid, node] of v.nodes) {
        node.classList.toggle("kn-off", !!show && !show.includes(nid));
        node.classList.toggle("kn-dim", !!focus && !focus.includes(nid));
        node.classList.toggle("kn-lit", lit.includes(nid));
      }
    }
    // Scroll/zoom of a list panel; "auto" keeps the last shown and focused lines in view.
    function viewport(pid, st) {
      const v = views[pid];
      if (!v.view) return null;
      const z = st.zoom || 1, H = v.view.clientHeight, pad = 24;
      const lines = [...v.list.children].filter(l => l.classList.contains("kn-l") && !l.classList.contains("kn-hide"));
      let y = 0;
      const line = n => v.list.children[n - 1];
      if (typeof st.scroll === "number") y = (line(st.scroll)?.offsetTop || 0) * z - pad;
      else {
        const last = lines[lines.length - 1];
        if (last) y = Math.max(0, (last.offsetTop + last.offsetHeight) * z + 16 - H);
        const f = lines.find(l => !l.classList.contains("kn-dim") && st.focus != null);
        if (f) { const ft = f.offsetTop * z - pad; const lf = [...lines].reverse().find(l => !l.classList.contains("kn-dim")); const fb = (lf.offsetTop + lf.offsetHeight) * z + pad; if (ft < y || fb > y + H) y = fb - ft > H ? ft : Math.max(0, ft - (H - (fb - ft)) / 2); }
      }
      const max = Math.max(0, v.list.offsetHeight * z - H);
      y = Math.round(Math.max(0, Math.min(y, max)));
      return { y, z };
    }

    // Anchor rect in scene coordinates for the state just applied.
    function anchorRect(a) {
      const { panel, lines, match, node } = parseAnchor(a), v = views[panel];
      const pr = v.rect;
      if (!pr) return null;
      if (!lines && !match && !node) return { ...pr };
      if (v.kind === "diagram") {
        const n = v.nodes.get(node || match);
        if (!n) return { ...pr };
        const o = offsetIn(n, el);
        return { x: o.x - n.offsetWidth / 2, y: o.y - n.offsetHeight / 2, w: n.offsetWidth, h: n.offsetHeight };
      }
      const all = [...v.list.children].filter(c => !c.classList.contains("kn-ghost"));
      let hit;
      if (lines) hit = all.slice(lines[0] - 1, lines[1]);
      else { const re = new RegExp(match); hit = [all.find(l => !l.classList.contains("kn-hide") && re.test(l.textContent))]; }
      hit = hit.filter(l => l && !l.classList.contains("kn-hide"));
      if (!hit.length) return { ...pr };
      const { y: sy, z } = v.vp || { y: 0, z: 1 }, lo = offsetIn(v.list, el), vo = offsetIn(v.view, el);
      const t = hit[0].querySelector(".kn-t") || hit[0];
      let x = lo.x + (hit[0].offsetLeft + t.offsetLeft) * z, w = Math.max(...hit.map(l => (l.querySelector(".kn-t") || l).offsetWidth)) * z;
      w = Math.max(40, Math.min(w, pr.x + pr.w - x - 12));
      let y = lo.y + hit[0].offsetTop * z - sy, h = (hit[hit.length - 1].offsetTop + hit[hit.length - 1].offsetHeight - hit[0].offsetTop) * z;
      const top = vo.y, bot = vo.y + v.view.clientHeight;
      y = Math.max(top, Math.min(y, bot - 8));
      h = Math.max(8, Math.min(h, bot - y));
      return { x, y, w, h };
    }

    // ---------- apply one state ----------
    function snapshot() {
      const s = { panels: {}, lines: {}, nodes: {}, note: null };
      for (const pid of ids) {
        const v = views[pid];
        s.panels[pid] = v.el.classList.contains("kn-off") ? null : v.rect && { ...v.rect };
        if (v.kind === "diagram") for (const [nid, n] of v.nodes) s.nodes[`${pid}:${nid}`] = { on: !n.classList.contains("kn-off"), dim: n.classList.contains("kn-dim") };
        else for (const [k, l] of v.lines) s.lines[k] = { on: l.isConnected && !l.classList.contains("kn-hide"), top: l.offsetTop, left: 0, dim: l.classList.contains("kn-dim"), mark: l.classList.contains("kn-mark"), el: l, pid };
        s[`vp:${pid}`] = v.vp;
      }
      if (!el.note.classList.contains("kn-off")) s.note = { x: el.note.offsetLeft, y: el.note.offsetTop, text: el.note.textContent };
      // Connectors already drawn stay put; only new ones draw on.
      s.links = new Set((el.linkEls || []).map(e => e.key));
      s.edges = new Set(ids.flatMap(pid => (views[pid].edgeEls || []).map(e => e.key)));
      return s;
    }
    function apply(i, { animate: anim = true, dir = 1 } = {}) {
      stopAuto();
      if (pb) pb.cancel();
      clearGhosts();
      const st = states[i];
      const before = cur < 0 || !anim ? null : snapshot();
      const fresh = cur < 0;
      cur = i;
      const W = el.clientWidth, H = el.clientHeight;
      const rects = solveLayout(st.layout, W, H);
      for (const pid of ids) {
        const v = views[pid], r = rects[pid], ps = st.panels[pid];
        v.title.textContent = ps.title || specs[pid].title || "";
        v.title.hidden = !v.title.textContent;
        v.el.classList.toggle("kn-off", !r);
        if (r) {
          v.rect = r;
          Object.assign(v.el.style, { left: `${r.x}px`, top: `${r.y}px`, width: `${r.w}px`, height: `${r.h}px` });
        }
        if (v.kind === "diagram") syncDiagram(pid, ps);
        else syncList(pid, ps);
      }
      for (const pid of ids) {
        const v = views[pid];
        if (!v.view) continue;
        v.vp = viewport(pid, st.panels[pid]) || { y: 0, z: 1 };
        v.list.style.transform = v.vp.y || v.vp.z !== 1 ? `translateY(${-v.vp.y}px) scale(${v.vp.z})` : "";
      }
      for (const pid of ids) if (views[pid].kind === "diagram") drawEdges(pid, st.panels[pid]);
      drawLinks(st);
      placeNoteEl(st.note);
      el.dataset.beat = String(i);
      if (!anim || !motion()) return (pb = play(null, { reduced: true }));
      const T = timing(st.timing, dir < 0 ? TIMING.back : 1);
      pb = play(choreograph(st, before, T, fresh), { reduced: false });
      for (const a of pb.anims) a.finished.catch(() => {});
      return pb;
    }

    function drawEdges(pid, ps) {
      const v = views[pid], svg = v.svg;
      for (const e of [...svg.querySelectorAll(".kn-e")]) e.remove();
      for (const e of [...v.body.querySelectorAll(".kn-label")]) e.remove();
      v.edgeEls = [];
      const rectOf = n => ({ x: n.offsetLeft - n.offsetWidth / 2, y: n.offsetTop - n.offsetHeight / 2, w: n.offsetWidth, h: n.offsetHeight });
      for (const e of v.edges) {
        const a = v.nodes.get(e.from), b = v.nodes.get(e.to);
        if (!a || !b || a.classList.contains("kn-off") || b.classList.contains("kn-off")) continue;
        const r = route(rectOf(a), rectOf(b));
        const g = sv("g", { class: "kn-e", "data-edge": `${e.from}>${e.to}` });
        const wire = sv("path", { class: "kn-wire", d: r.d, pathLength: 1 });
        const head = sv("path", { class: "kn-head", d: r.d, "marker-end": `url(#${id}-${pid}-ah)` });
        g.append(wire, head);
        svg.append(g);
        let label = null;
        if (e.label) (label = mk("div", "kn-label", { "aria-hidden": "true" }, e.label)), (label.style.left = `${r.mid.x}px`), (label.style.top = `${r.mid.y}px`), v.body.append(label);
        v.edgeEls.push({ key: `${pid}:${e.from}>${e.to}`, g, wire, head, label });
      }
    }
    function drawLinks(st) {
      for (const g of [...el.linkSvg.querySelectorAll(".kn-e")]) g.remove();
      el.labels.replaceChildren();
      el.linkEls = [];
      for (const l of st.links) {
        const a = anchorRect(l.from), b = anchorRect(l.to);
        if (!a || !b) continue;
        const r = route(a, b);
        const g = sv("g", { class: "kn-e", "data-link": `${l.from}>${l.to}` });
        const wire = sv("path", { class: "kn-wire", d: r.d, pathLength: 1 });
        const head = sv("path", { class: "kn-head", d: r.d, "marker-end": `url(#${id}-ah)` });
        g.append(wire, head);
        el.linkSvg.append(g);
        let label = null;
        if (l.label) (label = mk("div", "kn-label", {}, l.label)), (label.style.left = `${r.mid.x}px`), (label.style.top = `${r.mid.y}px`), el.labels.append(label);
        el.linkEls.push({ key: `${l.from}>${l.to}`, g, wire, head, label });
      }
    }
    function placeNoteEl(note) {
      const n = el.note;
      if (!note) return n.classList.add("kn-off");
      n.textContent = note.text || "";
      n.classList.remove("kn-off");
      const r = anchorRect(note.at) || { x: 0, y: 0, w: 0, h: 0 };
      const p = placeNote(r, { w: n.offsetWidth, h: n.offsetHeight }, el.clientWidth, el.clientHeight, note.side || "auto");
      n.dataset.side = p.side;
      Object.assign(n.style, { left: `${p.x}px`, top: `${p.y}px` });
    }

    // Four phases: exit (ghosts fade), layout (panels move, lines FLIP), enter (new content, typing), connect.
    function choreograph(st, before, T, fresh) {
      const exit = [], move = [], enter = [], focus = [], connect = [];
      const prevPanels = before ? before.panels : {};
      for (const pid of ids) {
        const v = views[pid], r = v.el.classList.contains("kn-off") ? null : v.rect, was = prevPanels[pid];
        if (r && !was) enter.push(animate(v.el, [{ opacity: 0, transform: "translateY(18px) scale(.985)" }, { opacity: 1, transform: "none" }], T.enter, "enter"));
        else if (!r && was) exit.push(animate(v.el, [{ opacity: 1, visibility: "visible", left: `${was.x}px`, top: `${was.y}px`, width: `${was.w}px`, height: `${was.h}px` }, { opacity: 0, visibility: "visible", left: `${was.x}px`, top: `${was.y}px`, width: `${was.w}px`, height: `${was.h}px` }], T.exit, "exit"));
        else if (r && was && (r.x !== was.x || r.y !== was.y || r.w !== was.w || r.h !== was.h))
          move.push(animate(v.el, [{ left: `${was.x}px`, top: `${was.y}px`, width: `${was.w}px`, height: `${was.h}px` }, { left: `${r.x}px`, top: `${r.y}px`, width: `${r.w}px`, height: `${r.h}px` }], T.move));
        if (v.view && before) {
          const pv = before[`vp:${pid}`], nv = v.vp;
          if (pv && r && was && (pv.y !== nv.y || pv.z !== nv.z)) move.push(animate(v.list, [{ transform: `translateY(${-pv.y}px) scale(${pv.z})` }, { transform: v.list.style.transform || "none" }], T.move));
        }
        if (!r) continue;
        if (v.kind === "diagram") {
          const nodes = [];
          for (const [nid, n] of v.nodes) {
            const p = before ? before.nodes[`${pid}:${nid}`] : null, on = !n.classList.contains("kn-off");
            if (on && (!p || !p.on || !was)) nodes.push(animate(n, [{ opacity: 0, transform: "translate(-50%,-50%) scale(.85)" }, { opacity: n.classList.contains("kn-dim") ? 0.3 : 1, transform: "translate(-50%,-50%)" }], T.enter, "emphasis"));
            else if (on && p && p.dim !== n.classList.contains("kn-dim")) focus.push(animate(n, [{ opacity: p.dim ? 0.3 : 1 }, { opacity: n.classList.contains("kn-dim") ? 0.3 : 1 }], T.enter));
          }
          enter.push(stagger(T.stagger * 2, nodes));
          const prevEdges = before ? before.edges || new Set() : new Set();
          for (const e of v.edgeEls) if (!prevEdges.has(e.key) || move.length) connect.push(drawOn(e, T, !prevEdges.has(e.key)));
          continue;
        }
        const typed = !!st.panels[pid].type, entering = [], types = [];
        for (const [k, line] of v.lines) {
          if (line.classList.contains("kn-hide")) continue;
          const p = before ? before.lines[k] : null, dim = line.classList.contains("kn-dim");
          if (!p || !p.on || !was) {
            if (typed && before) {
              const t = line.querySelector(".kn-t"), n = Math.max(1, (t?.textContent || "").length);
              types.push(animate(t, [{ clipPath: "inset(0 100% 0 0)" }, { clipPath: "inset(0 0 0 0)" }], Math.min(1400, Math.max(120, n * T.type)), `steps(${Math.min(n, 60)}, end)`));
            } else entering.push(animate(line, [{ opacity: 0, transform: "translateX(-14px)" }, { opacity: dim ? 0.3 : 1, transform: "none" }], T.enter, "enter"));
          } else {
            const dy = p.top - line.offsetTop;
            if (dy) move.push(animate(line, [{ transform: `translateY(${dy}px)` }, { transform: "none" }], T.move));
            if (p.dim !== dim) focus.push(animate(line, [{ opacity: p.dim ? 0.3 : 1 }, { opacity: dim ? 0.3 : 1 }], T.enter));
            if (!p.mark && line.classList.contains("kn-mark")) focus.push(animate(line, [{ backgroundColor: "transparent", borderLeftColor: "transparent" }, {}], T.enter));
          }
        }
        if (before) for (const k of Object.keys(before.lines)) {
          const p = before.lines[k];
          if (p.pid !== pid || !p.on || !was) continue;
          const line = v.lines.get(k);
          if (line && !line.classList.contains("kn-hide")) continue;
          exit.push(ghost(v, p, T));
        }
        enter.push(stagger(T.stagger, entering.slice(0, 40)), seq(types));
      }
      if (before) for (const e of el.linkEls) if (!(before.links || new Set()).has(e.key) || move.length) connect.push(drawOn(e, T, true));
      if (!before) for (const e of el.linkEls) connect.push(drawOn(e, T, true));
      const n = el.note;
      if (!n.classList.contains("kn-off")) {
        const p = before && before.note;
        if (!p) connect.push(animate(n, [{ opacity: 0, transform: "translateY(10px)" }, { opacity: 1, transform: "none" }], T.note, "enter"));
        else if (p.x !== n.offsetLeft || p.y !== n.offsetTop || p.text !== n.textContent)
          connect.push(animate(n, [{ transform: `translate(${p.x - n.offsetLeft}px, ${p.y - n.offsetTop}px)`, opacity: p.text !== n.textContent ? 0.4 : 1 }, { transform: "none", opacity: 1 }], T.note));
      } else if (before && before.note) exit.push(noteGhost(before.note, T));
      for (const t of st.transfer) connect.push(transfer(t, T));
      if (fresh) return seq(par(move), stagger(T.stagger * 2, enter), par(focus), stagger(T.stagger * 3, connect));
      return seq(par(exit), par(move), par(par(enter), par(focus)), stagger(T.stagger * 3, connect));
    }
    function drawOn(e, T, draw) {
      return par(
        draw ? animate(e.wire, [{ strokeDasharray: "1 1", strokeDashoffset: 1 }, { strokeDasharray: "1 1", strokeDashoffset: 0 }], T.draw, "standard") : animate(e.g, [{ opacity: 0 }, { opacity: 1 }], T.enter),
        seq(wait(draw ? T.draw * 0.8 : 0), animate(e.head, [{ opacity: 0 }, { opacity: 1 }], 120, "linear")),
        e.label ? seq(wait(T.draw * 0.5), animate(e.label, [{ opacity: 0, transform: "translate(-50%,-50%) scale(.9)" }, { opacity: 1, transform: "translate(-50%,-50%)" }], T.enter, "emphasis")) : null
      );
    }
    // Transient copies that leave: removed when their animation finishes or is cancelled.
    function track(node, a) {
      ghosts.add(node);
      const done = () => (node.remove(), ghosts.delete(node));
      if (a) a.finished.then(done, done);
      else done();
      return a;
    }
    function ghost(v, p, T) {
      return tween(({ delay, duration, easing }) => {
        const g = p.el.cloneNode(true);
        g.classList.add("kn-ghost");
        g.classList.remove("kn-hide");
        g.setAttribute("aria-hidden", "true");
        g.style.top = `${p.top}px`;
        v.list.append(g);
        return track(g, g.animate([{ opacity: p.dim ? 0.3 : 1, transform: "none" }, { opacity: 0, transform: "translateX(18px)" }], { delay, duration, easing, fill: "both" }));
      }, T.exit, "exit");
    }
    function noteGhost(p, T) {
      return tween(({ delay, duration, easing }) => {
        const g = mk("div", "kn-note", { "aria-hidden": "true" }, p.text);
        Object.assign(g.style, { left: `${p.x}px`, top: `${p.y}px` });
        el.append(g);
        return track(g, g.animate([{ opacity: 1 }, { opacity: 0 }], { delay, duration, easing, fill: "both" }));
      }, T.exit, "exit");
    }
    function transfer(t, T) {
      return tween(({ delay, duration }) => {
        const a = anchorRect(t.from), b = anchorRect(t.to);
        if (!a || !b) return null;
        const label = t.text || (() => { const x = parseAnchor(t.from); const v = views[x.panel]; if (!v || !x.lines) return "●"; const l = v.list.children[x.lines[0] - 1]; return (l?.textContent || "●").trim().slice(0, 40); })();
        const p = mk("div", "kn-packet", { "aria-hidden": "true" }, label);
        el.append(p);
        const x0 = a.x + Math.min(a.w, 260) / 2, y0 = a.y + a.h / 2, x1 = b.x + b.w / 2, y1 = b.y + b.h / 2;
        const w = p.offsetWidth, h = p.offsetHeight, lift = -Math.min(120, Math.hypot(x1 - x0, y1 - y0) * 0.18);
        Object.assign(p.style, { left: `${Math.round(x0 - w / 2)}px`, top: `${Math.round(y0 - h / 2)}px` });
        const dx = x1 - x0, dy = y1 - y0;
        return track(p, p.animate([
          { opacity: 0, transform: "translate(0,0) scale(.8)" },
          { opacity: 1, transform: "translate(0,0) scale(1)", offset: 0.15 },
          { opacity: 1, transform: `translate(${dx / 2}px, ${dy / 2 + lift}px)`, offset: 0.55 },
          { opacity: 1, transform: `translate(${dx}px, ${dy}px) scale(1)`, offset: 0.88 },
          { opacity: 0, transform: `translate(${dx}px, ${dy}px) scale(.6)` },
        ], { delay, duration, easing: EASE.standard, fill: "both" }));
      }, T.transfer);
    }
    function clearGhosts() {
      for (const g of ghosts) g.remove();
      ghosts.clear();
    }
    function stopAuto() { if (auto) clearTimeout(auto.timer), (auto = null); }
    function observe() {
      if (ro || !root.ResizeObserver) return;
      let last = `${el.clientWidth}x${el.clientHeight}`;
      ro = new root.ResizeObserver(() => {
        const now = `${el.clientWidth}x${el.clientHeight}`;
        if (now === last || cur < 0) return;
        last = now;
        apply(cur, { animate: false });
      });
      ro.observe(el);
    }

    const api = {
      config, states,
      get el() { return el || build(); },
      get beat() { return cur; },
      get count() { return states.length; },
      get playback() { return pb; },
      mount(host) { host.append(api.el); return api; },
      // Animate to beat i (from wherever the scene is). Returns the Playback.
      go(i, { dir } = {}) {
        api.el;
        const to = Math.max(0, Math.min(states.length - 1, i | 0));
        return apply(to, { animate: true, dir: dir ?? (to < cur ? -1 : 1) });
      },
      next() { return cur < states.length - 1 ? (api.go(cur + 1, { dir: 1 }), true) : false; },
      prev() { return cur > 0 ? (api.go(cur - 1, { dir: -1 }), true) : false; },
      // Deterministic frame: beat i at time t ms into its transition from beat i-1 (no t: the settled beat).
      seek(i, t) {
        api.el;
        if (t == null) return apply(i, { animate: false });
        if (i > 0) apply(i - 1, { animate: false });
        else cur = -1;
        const p = apply(i, { animate: true });
        p.pause();
        p.seek(t);
        return p;
      },
      pause() { stopAuto(); pb && pb.pause(); },
      resume() { pb && pb.resume(); },
      replay() { api.el; cur = -1; clearGhosts(); for (const v of Object.values(views)) v.el.classList.add("kn-off"); el.note.classList.add("kn-off"); return apply(0, { animate: true }); },
      // Cancel running animations: everything lands on the current beat's final frame.
      cancel() { stopAuto(); pb && pb.cancel(); clearGhosts(); },
      // Advance through every beat on its own, holding `hold` ms after each transition.
      play({ hold = 1400 } = {}) {
        const step = () => {
          if (cur >= states.length - 1) return (auto = null);
          const p = api.go(cur + 1, { dir: 1 });
          auto = { timer: setTimeout(step, p.dur + hold) };
        };
        stopAuto();
        auto = { timer: setTimeout(step, cur < 0 ? 0 : hold) };
        if (cur < 0) apply(0, { animate: true });
      },
      remaining() { return pb ? pb.remaining() : 0; },
      describe(i = cur) { return states[i]?.say || ""; },
      // Public reading-view equivalent: the narration plus each code panel's final text.
      reading() {
        const last = states[states.length - 1];
        const blocks = [];
        const said = states.map(s => s.say).filter(Boolean);
        if (said.length) blocks.push({ type: "text", text: said.join(" ") });
        for (const pid of ids) {
          const ps = last.panels[pid];
          if (specs[pid].kind === "code") blocks.push({ type: "code", text: `${ps.title || specs[pid].title || pid}\n${ps.src.join("\n")}` });
          else if (specs[pid].kind !== "diagram") blocks.push({ type: "text", text: `${ps.title || pid}: ${ps.items.map(x => (x.t ? `${x.t} ` : "") + x.text).join("; ")}` });
        }
        return { summary: config.label || said[0] || "", blocks };
      },
      // Standard Cracktro slide hooks; spread them into the object a slide's build() returns.
      slide() {
        return {
          enter(dir) {
            api.el;
            observe();
            if (dir < 0) apply(states.length - 1, { animate: false });
            else { cur = -1; clearGhosts(); for (const v of Object.values(views)) v.el.classList.add("kn-off"); el.note.classList.add("kn-off"); apply(0, { animate: true }); }
          },
          leave() { api.cancel(); if (ro) ro.disconnect(), (ro = null); },
          onNext: () => api.next(),
          onPrev: () => api.prev(),
          steps: () => [Math.max(0, cur), states.length - 1],
          describe: step => states[step]?.say || undefined,
          remaining: () => api.remaining(),
          still: () => api.cancel(),
        };
      },
    };
    return api;
  }

  // A whole slide module from a scene: CracktroDeck.slide({ id, css, build }) with a heading, the scene and its hooks.
  function slide({ id, title, kicker, scene: cfg, css, notes, reading, className = "" }) {
    const D = root.CracktroDeck;
    if (!D || typeof D.slide !== "function") throw new Error("CracktroKinetic.slide: load engine/runtime.js first");
    return D.slide({
      id,
      css: `.kn-slide{padding:72px 96px 64px;display:flex;flex-direction:column;gap:28px;box-sizing:border-box}.kn-slide>header{flex:none}.kn-slide .kn-kicker{margin:0 0 6px;color:#9198a1;font:600 22px/1.2 var(--mono);letter-spacing:.08em;text-transform:uppercase}.kn-slide h2{margin:0;font:700 56px/1.1 var(--display)}.kn-slide .kn-stage{position:relative;flex:1;min-height:0}${css || ""}`,
      build: () => {
        const sc = scene(typeof cfg === "function" ? cfg() : cfg);
        const stage = mk("div", "kn-stage");
        sc.mount(stage);
        const el = mk("section", `slide kn-slide ${className}`.trim(), {}, mk("header", "", {}, kicker ? mk("p", "kn-kicker", {}, kicker) : null, mk("h2", "", {}, title || "")), stage);
        return { el, notes, reading: reading || sc.reading(), kinetic: sc, ...sc.slide() };
      },
    });
  }

  return {
    EASE, TIMING, ease, timing,
    seq, par, stagger, wait, tween, animate, compile, play,
    strip, splitLines, parseRange, diffLines, rekey, normLayout, solveLayout, parseAnchor, route, placeNote,
    code, text, trace, diagram, resolve, presets, ...presets,
    scene, slide, injectCss, CSS,
  };
});
