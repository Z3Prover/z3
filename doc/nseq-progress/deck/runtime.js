/// <reference path="./runtime.d.ts" />
// Cracktro deck runtime: a reusable, content-free engine for full-screen slide decks.
// Classic script (no build, works from file://); load it before the deck script that calls CracktroDeck.create(config).
// It owns the stage, band headers, dock chrome, navigation, URL hash, search, slide map and animated background.
(() => {
  // this script's URL, readable only while it runs: lazily loaded engine files (pdf.js) sit beside it
  const RUNTIME_SRC = /** @type {HTMLScriptElement | null} */ (document.currentScript)?.src || "";
  // Release identity: the release bundle and the scaffold (from installer metadata) stamp this line; null is unversioned.
  const RELEASE = /** @type {CracktroDeck.Release | null} */ ({"repo":"githubnext/cracktro","tag":"v0.10.0"}); // cracktro-release
  // GitHub Pages serves every project site of an owner from one origin (owner.github.io/<repo>/), so saved viewer
  // preferences are keyed with the first path segment ("aw-skin@/repo/"); a deck at the site root keeps the bare name.
  // index.html's inline loader scripts (scaffold.mjs loaderBody, loaderAuto) apply the same rule.
  const STORE_SCOPE = /^\/([^/]+)\//.exec(globalThis.location?.pathname ?? "")?.[1];
  const storeKey = (/** @type {string} */ name) => (STORE_SCOPE ? `${name}@/${STORE_SCOPE}/` : name);
  // Learner evidence is deliberately independent of presentation locks and tour progress.
  function createLearning(/** @type {{ id: string, learning?: CracktroDeck.Learning }[]} */ slides, /** @type {Storage | null} */ storage, /** @type {string} */ key) {
    const byId = new Map(slides.map(slide => [slide.id, slide.learning]));
    const competencies = new Set(slides.flatMap(slide => [...(slide.learning?.teaches || []), ...(slide.learning?.assesses || [])]));
    const enabled = slides.some(slide => slide.learning);
    /** @type {CracktroDeck.LearnerState} */
    let saved = { visited: [], completed: [], competencies: [] };
    try {
      const data = JSON.parse(storage?.getItem(key) || "null");
      if (data && typeof data === "object") {
        const valid = (value, accepts) => Array.isArray(value) ? [...new Set(value.filter(id => typeof id === "string" && accepts(id)))] : [];
        saved = {
          visited: valid(data.visited, id => byId.has(id)),
          completed: valid(data.completed, id => !!byId.get(id)?.completion),
          competencies: valid(data.competencies, id => competencies.has(id)),
        };
      }
    } catch {}
    const save = () => { try { storage?.setItem(key, JSON.stringify(saved)); } catch {} };
    const add = (list, id) => { if (!list.includes(id)) { list.push(id); save(); } };
    return {
      visit: id => { if (enabled && byId.has(id)) add(saved.visited, id); },
      state: () => ({ visited: [...saved.visited], completed: [...saved.completed], competencies: [...saved.competencies] }),
      complete: (id, outcome) => {
        const activity = byId.get(id);
        if (!activity?.completion || activity.completion !== outcome) throw new Error(`CracktroDeck: invalid completion outcome for #${id}`);
        add(saved.completed, id);
      },
      demonstrate: competency => {
        if (!competencies.has(competency)) throw new Error(`CracktroDeck: unknown competency "${competency}"`);
        add(saved.competencies, competency);
      },
      activities: competency => {
        if (competency !== undefined && !competencies.has(competency)) throw new Error(`CracktroDeck: unknown competency "${competency}"`);
        return slides.filter(slide => slide.learning && (competency === undefined || slide.learning.teaches?.includes(competency) || slide.learning.assesses?.includes(competency)))
          .map(slide => {
            const missing = (slide.learning?.requires || []).filter(id => !saved.competencies.includes(id));
            const learning = { ...slide.learning };
            for (const key of ["teaches", "assesses", "requires"]) if (learning[key]) learning[key] = [...learning[key]];
            return { id: slide.id, learning, missing, ready: !missing.length };
          });
      },
    };
  }
  // ---------- diagnostics ----------
  // Namespaced logging through debug.js (window.CracktroDebug, beside runtime.js). Without ?debug=, localStorage
  // "debug" or window.DEBUG every logger is one shared no-op; with one, debug.js loads and the messages logged
  // meanwhile replay through it in order.
  const DEBUG_WANTED = (() => {
    try {
      return new URLSearchParams(location.search).has("debug") || !!localStorage.getItem("debug") || !!window.DEBUG;
    } catch {
      return false;
    }
  })();
  /** @type {CracktroDeck.DebugLogger} */
  const debugOff = Object.assign(() => {}, { enabled: false, namespace: "", extend: () => debugOff });
  /** @type {[string, any[]][] | null} */
  let debugQueue = null;
  const debugLoad = () => {
    debugQueue = [];
    const s = document.createElement("script");
    s.src = new URL("debug.js", RUNTIME_SRC || location.href).href;
    s.async = true;
    s.onload = s.onerror = () => {
      const queued = debugQueue ?? [];
      debugQueue = null;
      const lib = window.CracktroDebug;
      if (lib) for (const [ns, args] of queued) lib(ns)(...args);
    };
    document.head.append(s);
  };
  /** @returns {CracktroDeck.DebugLogger} */
  const debugLog = (/** @type {string} */ namespace) => {
    if (window.CracktroDebug) return window.CracktroDebug(namespace);
    if (!DEBUG_WANTED) return debugOff;
    if (!debugQueue) debugLoad();
    /** @type {CracktroDeck.DebugLogger | null} */
    let real = null;
    const log = Object.assign((/** @type {any[]} */ ...args) => {
      if ((real ??= window.CracktroDebug?.(namespace) ?? null)) real(...args);
      else debugQueue?.push([namespace, args]);
    }, { enabled: true, namespace, extend: (/** @type {string} */ sub, sep = ":") => debugLog(`${namespace}${sep}${sub}`) });
    return log;
  };
  // Presentation-aware diagnostics (diagnose.js beside runtime.js, loaded by controller.diagnose()). Only ?diagnose
  // (or window.CRACKTRO_DIAGNOSE) turns on the costly instrumentation: element creation sites and early errors.
  const DIAGNOSE = (() => {
    try {
      return new URLSearchParams(location.search).has("diagnose") || !!(/** @type {any} */ (window).CRACKTRO_DIAGNOSE);
    } catch {
      return false;
    }
  })();
  /** @type {WeakMap<Element, string>} */
  const diagSites = new WeakMap();
  /** @type {CracktroDeck.DiagnosticError[]} */
  const diagErrors = [];
  /** @type {Map<string, string>} */
  const diagModules = new Map();
  /** @type {Promise<CracktroDeck.Diagnostics> | null} */
  let diagnoseApi = null;
  if (DIAGNOSE) {
    const E = /** @type {{ stackTraceLimit?: number }} */ (/** @type {unknown} */ (Error));
    E.stackTraceLimit = Math.max(E.stackTraceLimit || 0, 30);
    const where = (/** @type {any} */ t) => (t instanceof Element ? `${t.localName}${t.id ? `#${t.id}` : ""}` : undefined);
    addEventListener("error", e => {
      const t = /** @type {any} */ (e.target);
      // the element rides along non-enumerably so diagnose.js can scope the error to its slide
      if (t && t !== window && t instanceof Element) diagErrors.push(Object.defineProperty({ kind: "resource", message: `failed to load ${t.getAttribute("src") || t.getAttribute("href") || ""}`, target: where(t), url: /** @type {any} */ (t).currentSrc || /** @type {any} */ (t).src || /** @type {any} */ (t).href }, "element", { value: t }));
      else diagErrors.push({ kind: "exception", message: String(e.message || e.error), source: e.filename ? `${e.filename}:${e.lineno}:${e.colno}` : undefined });
    }, true);
    addEventListener("unhandledrejection", e => diagErrors.push({ kind: "rejection", message: String(e.reason?.message ?? e.reason) }));
  }
  // The first stack frame outside runtime.js: where the deck asked for this element.
  /** @template {Element} T @param {T} el @returns {T} */
  const diagMark = el => {
    const stack = new Error().stack?.split("\n") || [];
    for (const line of stack) {
      const m = /((?:https?|file):\/\/[^\s()]+):(\d+):(\d+)/.exec(line);
      if (m && m[1] !== RUNTIME_SRC) {
        diagSites.set(el, `${m[1]}:${m[2]}:${m[3]}`);
        break;
      }
    }
    return el;
  };
  const dbgNav = debugLog("cracktro:nav");
  const dbgPdf = debugLog("cracktro:pdf");
  const dbgSpeech = debugLog("cracktro:speech");
  const dbgPresenter = debugLog("cracktro:presenter");
  // ---------- helpers ----------
  const SVG_NS = "http://www.w3.org/2000/svg";
  // Labels in these elements stay literal text even when they look like markup.
  const SVG_TEXT_TAGS = new Set(["text", "tspan", "textPath", "title", "desc", "style", "script"]);
  /** @template {HTMLElement | SVGElement} T @param {T} el */
  const populateElement = (el, attrs, kids, svg = false) => {
    for (const [k, v] of Object.entries(attrs)) {
      if (k === "style" && typeof v === "object") for (const [p, x] of Object.entries(v)) p.startsWith("--") ? el.style.setProperty(p, x) : (el.style[p] = x);
      else if (k.startsWith("--")) el.style.setProperty(k, v);
      else if (k === "innerHTML" || k === "outerHTML") {
        if (v !== "") throw new TypeError(`Pass DOM children instead of ${k}`);
        if (k === "innerHTML") el.replaceChildren();
        else el.remove();
      }
      else if (k === "textContent" || (!svg && k in el && k !== "class")) el[k] = v;
      else el.setAttribute(k, v);
    }
    const children = kids.flat(Infinity).filter(k => k != null);
    if (svg && !SVG_TEXT_TAGS.has(el.localName)) for (const k of children) if (typeof k === "string" && /<[a-z][\w:-]*[\s/>]/i.test(k))
      throw new TypeError(`Pass SVG DOM children built with s() instead of markup strings: ${k.slice(0, 60)}`);
    el.append(...children);
    return el;
  };
  // Fuzzy matching for the slide search (CracktroDeck.fuzzy). engine/graph.js keeps an identical copy for its node
  // search worker (graph.test.mjs checks they match); change both together.
  // fuzzyBounds: tightest bounded window [start, end) of `text` holding the characters of `term` in order, or null.
  // The window is at most one and a half times the term, so scattered letters never match.
  function fuzzyBounds(text, term) {
    const n = term.length,
      max = n + Math.ceil(n / 2);
    /** @type {[number, number] | null} */
    let best = null;
    for (let i = text.indexOf(term[0]); i >= 0; i = text.indexOf(term[0], i + 1)) {
      let j = i,
        k = 0;
      for (; j < text.length && k < n && j - i < max; j++) if (text[j] === term[k]) k++;
      if (k < n) continue;
      let b = j - 1;
      for (k = n - 1; k >= 0; b--) if (text[b] === term[k]) k--;
      b++;
      if (!best || j - b < best[1] - best[0] || (j - b === best[1] - best[0] && /\W/.test(text[b - 1] || " ") && !/\W/.test(text[best[0] - 1] || " "))) best = [b, j];
      if (j - b === n && (b === 0 || /\W/.test(text[b - 1]))) break; // contiguous at a word start: cannot do better
      i = Math.max(i, b);
    }
    return best;
  }
  // fuzzyScore: term length / window width, plus a word-start bonus and a small bonus for matching early.
  function fuzzyScore(text, [b, e], n) {
    return n / (e - b) + (b === 0 || /\W/.test(text[b - 1]) ? 0.5 : 0) + 0.25 * (1 - Math.min(b, 400) / 400);
  }
  const h = (tag, attrs = {}, ...kids) => populateElement(DIAGNOSE ? diagMark(document.createElement(tag)) : document.createElement(tag), attrs, kids);
  /** @template {keyof SVGElementTagNameMap} K @param {K} tag @param {Record<string, any>} [attrs] @param {...CracktroDeck.Child} kids */
  const svgElement = (tag, attrs = {}, ...kids) => {
    const el = document.createElementNS(SVG_NS, tag);
    return populateElement(DIAGNOSE ? diagMark(el) : el, attrs, kids, true);
  };
  const fragment = (...nodes) => {
    const f = document.createDocumentFragment();
    f.append(...nodes);
    return f;
  };
  const strokeIcon = (attrs, ...kids) => svgElement("svg", { viewBox: "0 0 24 24", fill: "none", stroke: "currentColor", "stroke-width": 2, "stroke-linecap": "round", "stroke-linejoin": "round", ...attrs }, ...kids);
  const path = (d, attrs = {}) => svgElement("path", { d, ...attrs });
  // Only runtime chrome uses this builder. Public h(), slide classes and author CSS stay verbatim.
  const chromeClass = name => /^(?:(?:prv|fz|smp|shr|tmr|lby|tourp|awd|evd|evb|cc|kb|ph|ct-a11y)(?:-[\w-]+)?|bg|gridc|wash|progress|skt|dots|drow|stp|vnb|vnb-t|arrows|notes|snd|fzb|smb|ntb|ksb|ccb|vcb|pwb|tmb|wzb|shb|mob|drb|ink|ink-pad|proto|xbadge)$/.test(name) && !["cc-on", "evd-hold", "tmr-vt"].includes(name) ? `cr-${name}` : name;
  const chromeClasses = names => String(names).replace(/\S+/g, chromeClass);
  const chromeSelector = selector => selector.replace(/\.([a-zA-Z_][\w-]*)/g, (_, name) => `.${chromeClass(name)}`);
  const chromeElement = (tag, attrs = {}, ...kids) => h(tag, attrs.class == null ? attrs : { ...attrs, class: chromeClasses(attrs.class) }, ...kids);
  /** @overload @param {"svg"} tag @param {Record<string, any>} [attrs] @param {...CracktroDeck.Child} kids @returns {SVGSVGElement} */
  /** @template {keyof HTMLElementTagNameMap} K @overload @param {K} tag @param {Record<string, any>} [attrs] @param {...CracktroDeck.Child} kids @returns {HTMLElementTagNameMap[K]} */
  /** @overload @param {string} tag @param {Record<string, any>} [attrs] @param {...CracktroDeck.Child} kids @returns {HTMLElement | SVGSVGElement} */
  /** @param {string} tag @param {Record<string, any>} [attrs] @param {...CracktroDeck.Child} kids */
  function deckElement(tag, attrs = {}, ...kids) {
    return tag === "svg" ? svgElement(tag, attrs, ...kids) : h(tag, attrs, ...kids);
  }

  // A desktop mobile layout viewport, not a change to the deck's authoring coordinates.
  const desktopViewport = (config, search) => {
    const raw = new URLSearchParams(search).get("viewport");
    const match = raw?.match(/^([1-9]\d{2,4})x([1-9]\d{2,4})$/);
    if (match && match.slice(1).every(n => +n >= 320 && +n <= 16384)) return { width: +match[1], height: +match[2] };
    return config.forceDesktop ? { width: config.width ?? 1920, height: config.height ?? 1080 } : null;
  };
  const desktopMedia = (query, viewport) => query
    .replace(/\(\s*(?:(min|max)-)?(width|height)\s*:\s*([\d.]+)px\s*\)/gi, (_, bound, axis, n) => {
      const actual = viewport[axis.toLowerCase()], target = +n;
      const matches = bound?.toLowerCase() === "min" ? actual >= target : bound?.toLowerCase() === "max" ? actual <= target : actual === target;
      return matches ? "(min-width: 0px)" : "(max-width: 0px)";
    })
    .replace(/\(\s*(width|height)\s*(<=|>=|<|>|=)\s*([\d.]+)px\s*\)/gi, (_, axis, op, n) => {
      const actual = viewport[axis.toLowerCase()], target = +n;
      const matches = op === "<=" ? actual <= target : op === ">=" ? actual >= target : op === "<" ? actual < target : op === ">" ? actual > target : actual === target;
      return matches ? "(min-width: 0px)" : "(max-width: 0px)";
    })
    .replace(/\(\s*orientation\s*:\s*(portrait|landscape)\s*\)/gi, (_, orientation) =>
      (viewport.width > viewport.height ? "landscape" : "portrait") === orientation.toLowerCase() ? "(min-width: 0px)" : "(max-width: 0px)");
  let DESKTOP_VIEWPORT = null;
  const createSettler = (read, busy, emit) => {
    let revision = 0, settled = false, quiet = 0, key = "";
    const waiting = new Set();
    const invalidate = () => { revision++; settled = false; quiet = 0; };
    const state = () => {
      const current = read();
      return { ...current, revision, settled: settled && JSON.stringify([current.index, current.id, current.steps]) === key && !busy() };
    };
    const frame = () => {
      const current = read();
      const next = JSON.stringify([current.index, current.id, current.steps]);
      if (next !== key) { key = next; invalidate(); }
      if (settled) return;
      if (busy()) { settled = false; quiet = 0; return; }
      if (++quiet < 2) return;
      settled = true;
      const snapshot = state();
      for (const done of waiting) done(snapshot);
      waiting.clear();
      emit(snapshot);
    };
    const whenSettled = ({ timeout = 10000 } = {}) => {
      if (!Number.isFinite(timeout) || timeout <= 0) return Promise.reject(new Error("CracktroDeck: settle timeout must be positive"));
      const current = state();
      if (current.settled) return Promise.resolve(current);
      if (settled) invalidate();
      return new Promise((resolve, reject) => {
        const done = snapshot => { clearTimeout(timer); waiting.delete(done); resolve(snapshot); };
        const timer = setTimeout(() => {
          waiting.delete(done);
          reject(new Error(`CracktroDeck: did not settle within ${timeout}ms`));
        }, timeout);
        waiting.add(done);
      });
    };
    return { state, invalidate, frame, whenSettled };
  };
  // controller.go's target: a stable slide id (a leading # is ignored, as in links) or a 0-based index, which
  // clamps to the deck like keyboard navigation. Anything else throws before navigation starts.
  /** @param {{ id?: string }[]} slides @param {unknown} target */
  const slideTarget = (slides, target) => {
    if (typeof target === "number" && (Number.isInteger(target) || target === Infinity || target === -Infinity))
      return Math.max(0, Math.min(slides.length - 1, target));
    if (typeof target === "string") {
      const id = target.replace(/^#/, "");
      const n = id ? slides.findIndex(s => s.id === id) : -1;
      if (n < 0) throw new Error(`CracktroDeck: unknown slide id "${id}"; use an id or index from deck().list()`);
      return n;
    }
    throw new TypeError(`CracktroDeck: go() needs a slide id or a 0-based integer index, got ${typeof target === "number" ? target : typeof target}`);
  };
  // Split text into per-character spans so each letter can move on its own.
  let charIndex = 0;
  const letters = (text, cls = "") =>
    h(
      "span",
      { class: `line ${cls}` },
      [...text].map((c, j) => (c === " " ? " " : h("span", { class: "ch", "--i": charIndex++, "--bx": `${-j * 120}px` }, c)))
    );
  const resetIndex = () => (charIndex = 0);

  // ANSI highlighting: an agent colours source code itself by writing terminal SGR escape codes (ESC[…m: bold, dim,
  // italic, underline, inverse, strike; 16, 256 and 24-bit colours) into the text, and ansi(src) renders them as styled
  // spans (DOM nodes, never markup). Other escape sequences are dropped. Colours 0-15 resolve to --cr-ansi-<n> CSS
  // variables so a theme or the reading view's palette can retune them; 256-colour cube and grey entries and 24-bit
  // colours become hex. SGR state carries across lines, as in a terminal.
  const ANSI_ESC = /\x1b\[([0-?]*)[ -/]*([@-~])|\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)?|\x1b[@-_]?/g;
  const ansiStrip = text => String(text ?? "").replace(ANSI_ESC, "");
  const ansiHex = (r, g, b) => `#${[r, g, b].map(v => Math.max(0, Math.min(255, v | 0)).toString(16).padStart(2, "0")).join("")}`;
  const ansi256 = n => {
    if (!(n >= 0 && n <= 255)) return null;
    if (n < 16) return n;
    if (n >= 232) return ansiHex(8 + (n - 232) * 10, 8 + (n - 232) * 10, 8 + (n - 232) * 10);
    const c = v => (v ? 55 + v * 40 : 0);
    return ansiHex(c(Math.floor((n - 16) / 36)), c(Math.floor((n - 16) / 6) % 6), c((n - 16) % 6));
  };
  // Lines of styled runs: [{ text, fg?, bg?, bold?, dim?, italic?, underline?, strike?, inverse? }][]; a colour is a
  // palette index 0-15 or a hex string. Accepts one string (split on newlines) or an array of lines.
  const ansiParse = src => {
    const text = Array.isArray(src) ? src.join("\n") : String(src ?? "");
    /** @type {Record<string, any>} */
    let st = {};
    const lines = [[]];
    const push = t => {
      const parts = t.split(/\r?\n/);
      parts.forEach((p, i) => {
        if (i) lines.push([]);
        if (!p) return;
        const line = lines[lines.length - 1], prev = line[line.length - 1], { text: _, ...ps } = prev || {};
        if (prev && JSON.stringify(ps) === JSON.stringify(st)) prev.text += p;
        else line.push({ text: p, ...st });
      });
    };
    const sgr = params => {
      const ps = params === "" ? [0] : params.split(";").map(p => (p === "" ? 0 : +p));
      st = { ...st };
      for (let i = 0; i < ps.length; i++) {
        const p = ps[i];
        if (p === 0) st = {};
        else if (p === 1) st.bold = true;
        else if (p === 2) st.dim = true;
        else if (p === 3) st.italic = true;
        else if (p === 4 || p === 21) st.underline = true;
        else if (p === 7) st.inverse = true;
        else if (p === 9) st.strike = true;
        else if (p === 22) delete st.bold, delete st.dim;
        else if (p === 23) delete st.italic;
        else if (p === 24) delete st.underline;
        else if (p === 27) delete st.inverse;
        else if (p === 29) delete st.strike;
        else if (p >= 30 && p <= 37) st.fg = p - 30;
        else if (p >= 90 && p <= 97) st.fg = p - 82;
        else if (p >= 40 && p <= 47) st.bg = p - 40;
        else if (p >= 100 && p <= 107) st.bg = p - 92;
        else if (p === 39) delete st.fg;
        else if (p === 49) delete st.bg;
        else if (p === 38 || p === 48) {
          const key = p === 38 ? "fg" : "bg";
          let c = null;
          if (ps[i + 1] === 5) (c = ansi256(ps[i + 2])), (i += 2);
          else if (ps[i + 1] === 2) (c = ps.slice(i + 2, i + 5).length === 3 ? ansiHex(ps[i + 2], ps[i + 3], ps[i + 4]) : null), (i += 4);
          if (c != null) st[key] = c;
        }
      }
      for (const k of Object.keys(st)) if (st[k] == null) delete st[k];
    };
    let at = 0;
    for (const m of text.matchAll(ANSI_ESC)) {
      push(text.slice(at, m.index));
      at = /** @type {number} */ (m.index) + m[0].length;
      if (m[2] === "m") sgr(m[1]);
    }
    push(text.slice(at));
    return lines;
  };
  const ansiVar = c => (typeof c === "number" ? `var(--cr-ansi-${c})` : c);
  // DOM children for one parsed line: plain strings for unstyled runs, spans otherwise.
  const ansiRuns = runs =>
    runs.map(({ text, fg, bg, bold, dim, italic, underline, strike, inverse }) => {
      let f = fg == null ? null : ansiVar(fg),
        b = bg == null ? null : ansiVar(bg);
      if (inverse) [f, b] = [b ?? "var(--cr-ansi-bgd)", f ?? "var(--cr-ansi-fgd)"];
      const cls = [f && "cr-ansi-fg", b && "cr-ansi-bg", bold && "cr-ansi-b", dim && "cr-ansi-d", italic && "cr-ansi-i", underline && "cr-ansi-u", strike && "cr-ansi-s"].filter(Boolean);
      return cls.length ? h("span", { class: cls.join(" "), ...(f && { "--f": f }), ...(b && { "--b": b }) }, text) : text;
    });
  /** @param {string | readonly string[]} src @param {CracktroDeck.AnsiOptions} [options] */
  const ansi = (src, options = {}) => {
    if (typeof src !== "string" && !(Array.isArray(src) && src.every(l => typeof l === "string"))) throw new Error("CracktroDeck.ansi: src must be a string or an array of strings");
    const { first, mark = [], label } = options ?? {};
    if (first != null && (!Number.isInteger(first) || first < 1)) throw new Error("CracktroDeck.ansi: first must be a 1-based line number");
    const lines = ansiParse(src),
      l0 = first ?? 1,
      last = l0 + lines.length - 1;
    if (!Array.isArray(mark) || mark.some(n => !Number.isInteger(n) || n < l0 || n > last)) throw new Error(`CracktroDeck.ansi: mark lines must lie in ${l0}-${last}`);
    return h(
      "pre",
      { class: first != null ? "cr-ansi cr-ansi-num" : "cr-ansi", tabIndex: 0, ...(label && { "aria-label": label }) },
      lines.map((runs, i) => {
        const n = l0 + i,
          on = mark.includes(n);
        return h(on ? "mark" : "span", { class: "cr-ansi-l", "data-line": n }, first != null ? h("span", { class: "cr-ansi-n", "aria-hidden": "true" }, String(n)) : null, runs.length ? ansiRuns(runs) : " ");
      })
    );
  };
  ansi.strip = ansiStrip;

  // Slide parts: key caps, a slide heading and a labelled card. Runtime CSS styles them at zero specificity (:where).
  const kbd = key => h("kbd", { class: "cr-kbd" }, key);
  const keys = (...ks) => h("span", { class: "cr-keys" }, ks.flat(Infinity).map(kbd));
  const head = (kicker, title, lede) =>
    h("header", { class: "cr-head" }, kicker ? h("div", { class: "kicker" }, kicker) : null, h("h2", {}, title), lede ? h("p", { class: "cr-lede" }, lede) : null);
  const card = (label, title, ...body) =>
    h("div", { class: "cr-card" }, label ? h("div", { class: "cr-card-label" }, label) : null, title ? h("h3", {}, title) : null, ...body);

  /** @param {string} id @param {CracktroDeck.ImageOptions} options @returns {HTMLElement} */
  function image(id, options = {}) {
    const frame = imageLayer(id, options, false);
    if (!options.layers?.length) return frame;
    if (!frame.querySelector("[data-ct-disclosure]")) throw new Error("CracktroDeck.image: a shared disclosure requires an AI scene");
    frame.setAttribute("data-ct-scene", "");
    for (const layer of options.layers) {
      const { x, y, width, height } = layer;
      if (![x, y, width, height].every(v => Number.isFinite(v) && v >= 0) ||
          x + width > parseFloat(frame.style.width) || y + height > parseFloat(frame.style.height))
        throw new Error("CracktroDeck.image: layer outside scene");
      const node = imageLayer(layer.id, layer, true);
      Object.assign(node.style, { position: "absolute", left: `${x}px`, top: `${y}px` });
      frame.append(node);
    }
    return frame;
  }

  /** @param {string} id @param {CracktroDeck.ImageOptions} options @param {boolean} shared */
  function imageLayer(id, options, shared) {
    const fail = detail => { throw new Error(`CracktroDeck.image("${id}"): ${detail}`); };
    const matches = window.CracktroImages?.assets?.filter(asset => asset.id === id);
    if (!matches?.length) fail("unknown asset; load images.js before slides");
    if (matches.length !== 1) fail("duplicate asset");
    const { path, width: iw, height: ih, alt, source } = matches[0];
    if (typeof path !== "string" || !/^(?:[\w-][\w.-]*\/)*[\w-][\w.-]*\.(png|jpe?g|webp)$/i.test(path))
      fail("expected a deck-relative image path");
    if (!["generated", "ai-edited", "authentic"].includes(source) || typeof alt !== "string" || !alt.trim())
      fail("invalid source or alt");
    if (![iw, ih].every(n => Number.isSafeInteger(n) && n > 0)) fail("invalid source dimensions");
    const { fit = "cover", crop = [0, 0, 1, 1], focal, safe } = options;
    if (fit !== "cover" && fit !== "contain") fail("expected cover or contain");
    const normalized = (v, length) => Array.isArray(v) && v.length === length && Array.from(v).every(n => Number.isFinite(n) && n >= 0 && n <= 1);
    const rect = v => normalized(v, 4) && v[2] > 0 && v[3] > 0 && v[0] + v[2] <= 1 && v[1] + v[3] <= 1;
    if (!rect(crop)) fail("invalid normalized crop");
    const aspect = iw * crop[2] / (ih * crop[3]);
    const width = options.width ?? (options.height === undefined ? iw * crop[2] : options.height * aspect);
    const height = options.height ?? width / aspect;
    if (![width, height].every(n => Number.isFinite(n) && n > 0)) fail("expected positive width and height");
    if (focal !== undefined && !normalized(focal, 2)) fail("invalid normalized focal point");
    if (safe !== undefined && !rect(safe)) fail("invalid normalized safe area");

    // Fit a uniformly scaled source into an inner clipping window. With contain,
    // pixels outside the crop must not fill the frame's gutters.
    const scale = (fit === "cover" ? Math.max : Math.min)(width / (iw * crop[2]), height / (ih * crop[3]));
    const axis = (i, size, frame) => {
      const full = size * scale, extent = Math.min(frame, full * crop[i + 2]), span = extent / full;
      let min = crop[i], max = crop[i] + crop[i + 2] - span;
      if (safe) {
        min = Math.max(min, safe[i] + safe[i + 2] - span);
        max = Math.min(max, safe[i]);
        if (min > max + 1e-10) fail("safe area would be clipped; adjust crop or use contain");
      }
      const focus = focal?.[i] ?? crop[i] + crop[i + 2] / 2;
      return { full, extent, offset: -full * Math.max(min, Math.min(max, focus - span / 2)) };
    };
    const x = axis(0, iw, width), y = axis(1, ih, height);
    const frame = h("div", {
      "data-ct-image": id,
      style: `position:relative;flex:none;width:${width}px;height:${height}px`,
    });
    if (shared && source === "authentic") fail("authentic images must be placed separately from an AI scene");
    if (!shared && source !== "authentic") {
      if (width < 196 || height < 56) fail("frame too small for disclosure (minimum 196 × 56)");
      // A real, non-cropped sibling, not a pseudo-element or baked into the asset.
      // Reset skin and slide typography, including important rules, and preserve it in print.
      const badge = h("span", {
        "data-ct-disclosure": source,
        style: `all:initial!important;visibility:inherit!important;position:absolute!important;top:8px!important;right:8px!important;z-index:2147483647!important;
          width:180px!important;height:40px!important;font:bold 22px/40px Arial,sans-serif!important;text-align:center!important;
          white-space:nowrap!important;color:#fff!important;background:#111!important;print-color-adjust:exact!important`,
      }, "Made by AI");
      frame.append(badge);
      // Slide steps can rewrite descendants. Restore the engine-owned badge before paint.
      const original = badge.cloneNode(true);
      const protect = new MutationObserver(() => {
        if (badge.parentNode !== frame) frame.append(badge);
        if (!badge.isEqualNode(original)) {
          for (const attr of [...badge.attributes]) badge.removeAttribute(attr.name);
          for (const attr of original.attributes) badge.setAttribute(attr.name, attr.value);
          badge.textContent = original.textContent;
        }
      });
      protect.observe(frame, { childList: true });
      protect.observe(badge, { attributes: true, childList: true, characterData: true, subtree: true });
    }
    frame.append(h("div", {
      style: `position:absolute;isolation:isolate!important;overflow:hidden;left:${(width - x.extent) / 2}px;top:${(height - y.extent) / 2}px;width:${x.extent}px;height:${y.extent}px`,
    }, h("img", {
      src: path, alt, width: iw, height: ih,
      style: `position:absolute;max-width:none;max-height:none;left:${x.offset}px;top:${y.offset}px;width:${x.full}px;height:${y.full}px`,
    })));
    return frame;
  }

  /** @param {HTMLElement} el @param {number} [n] @param {CracktroDeck.RevealOptions} [options] @returns {CracktroDeck.Reveal} */
  const reveal = (el, n = 0, options = {}) => {
    if (!Number.isInteger(n) || n < 0) throw new Error("CracktroDeck.reveal: step count must be a nonnegative integer");
    const { onStep, describe, stillClass, figure } = options ?? {};
    if (figure != null) {
      if (typeof figure.el?.setAttribute !== "function") throw new Error("CracktroDeck.reveal: figure.el must be an element");
      if (!Array.isArray(figure.labels) || figure.labels.length !== n + 1 || !Array.from(figure.labels).every(label => typeof label === "string" && label.trim()))
        throw new Error(`CracktroDeck.reveal: figure.labels must contain a nonempty string for each step 0..${n}`);
    }
    if (onStep != null && typeof onStep !== "function") throw new Error("CracktroDeck.reveal: onStep must be a function");
    if (describe != null && typeof describe !== "function" && (!Array.isArray(describe) || !describe.every(d => typeof d === "string")))
      throw new Error("CracktroDeck.reveal: describe must be an array of strings or a function");
    if (stillClass != null && (typeof stillClass !== "string" || !stillClass.trim() || /\s/.test(stillClass)))
      throw new Error("CracktroDeck.reveal: stillClass must be a single class name");
    const valid = at => Number.isInteger(at) && at >= 0 && (n === 0 || at <= n);
    const items = [...el.querySelectorAll("[data-step]")].map(node => {
      const raw = node.getAttribute("data-step"), at = Number(raw);
      if (!raw?.trim() || !valid(at)) throw new Error(`CracktroDeck.reveal: invalid data-step "${raw}" for ${n} steps`);
      return { node, at };
    });
    // data-lit="1 3": lit (cr-reveal-lit) exactly at the listed steps, independent of the data-step reveal states.
    const lit = [...el.querySelectorAll("[data-lit]")].map(node => {
      const raw = node.getAttribute("data-lit") ?? "", at = raw.trim() ? raw.trim().split(/\s+/).map(Number) : [];
      if (!at.every(valid)) throw new Error(`CracktroDeck.reveal: invalid data-lit "${raw}" for ${n} steps`);
      return { node, at };
    });
    let i = 0;
    /** @param {1 | -1} dir @param {boolean} instant */
    const paint = (dir, instant) => {
      el?.classList?.toggle?.("cr-still", instant);
      if (stillClass) el?.classList?.toggle?.(stillClass, instant);
      for (const { node, at } of items) {
        const state = n === 0 || at === i ? "current" : at < i ? "previous" : "future";
        node.classList.add("cr-reveal-item");
        for (const name of ["future", "current", "previous"]) node.classList.toggle(`cr-reveal-${name}`, name === state);
      }
      for (const { node, at } of lit) node.classList.toggle("cr-reveal-lit", at.includes(i));
      if (el?.dataset) el.dataset.step = String(i);
      if (figure) figure.el.setAttribute("aria-label", figure.labels[i]);
      onStep?.(i, n, { direction: dir, instant });
    };
    const reset = (dir = 1) => { i = dir < 0 ? n : 0; paint(dir < 0 ? -1 : 1, false); };
    const still = () => { i = n; paint(1, true); };
    const describeStep = typeof describe === "function" ? describe : Array.isArray(describe) ? (/** @type {number} */ step) => describe[step - 1] : undefined;
    reset();
    return {
      reset,
      enter: reset,
      still,
      steps: () => [i, n],
      onNext() { if (i >= n) return false; i++; paint(1, false); return true; },
      onPrev() { if (i <= 0) return false; i--; paint(-1, false); return true; },
      ...(describeStep ? { describe: describeStep } : {}),
    };
  };

  /** @param {number} [n] @param {CracktroDeck.StepperOptions} [options] @returns {CracktroDeck.Stepper} */
  const stepper = (n = 0, options = {}) => {
    if (!Number.isInteger(n) || n < 0) throw new Error("CracktroDeck.stepper: step count must be a nonnegative integer");
    const { el = null, onStep, describe, stillClass } = options ?? {};
    if (onStep != null && typeof onStep !== "function") throw new Error("CracktroDeck.stepper: onStep must be a function");
    if (describe != null && typeof describe !== "function" && (!Array.isArray(describe) || !describe.every(d => typeof d === "string")))
      throw new Error("CracktroDeck.stepper: describe must be an array of strings or a function");
    if (stillClass != null && (typeof stillClass !== "string" || !stillClass.trim() || /\s/.test(stillClass)))
      throw new Error("CracktroDeck.stepper: stillClass must be a single class name");
    let i = 0;
    /** @param {1 | -1} dir @param {boolean} instant */
    const paint = (dir, instant) => {
      el?.classList?.toggle?.("cr-still", instant);
      if (stillClass) el?.classList?.toggle?.(stillClass, instant);
      if (el?.dataset) el.dataset.step = String(i);
      onStep?.(i, n, { direction: dir, instant });
    };
    const reset = (dir = 1) => { i = dir < 0 ? n : 0; paint(dir < 0 ? -1 : 1, false); };
    const still = () => { i = n; paint(1, true); };
    const describeStep = typeof describe === "function" ? describe : Array.isArray(describe) ? (/** @type {number} */ step) => describe[step - 1] : undefined;
    reset();
    return {
      reset,
      enter: reset,
      still,
      current: () => i,
      steps: () => [i, n],
      onNext() { if (i >= n) return false; i++; paint(1, false); return true; },
      onPrev() { if (i <= 0) return false; i--; paint(-1, false); return true; },
      ...(describeStep ? { describe: describeStep } : {}),
    };
  };

  // Show evidence: evidence(cfg) returns a button a slide places where its demo makes a claim. It opens a modal panel
  // with an excerpt bundled in the deck (no network request) while the slide's clock and CSS animations hold still;
  // Esc or Close returns focus to the button and the demo resumes from the same point. A file excerpt (YAML or Markdown)
  // must link to its exact lines at a pinned commit: a blob permalink with a full SHA, ?plain=1 (code view, so Markdown
  // files show line numbers instead of rendering) and a matching #L<first>-L<last> anchor. A generated-item excerpt
  // (issue, pull request or comment a workflow posted) quotes lines of its body (numbered from 1), renders them as
  // light Markdown, links the item itself, may state its `outcome` (closed as completed, merged, resolved) and may
  // nest the workflow `source` excerpt that produced it.
  const EVIDENCE_KINDS = {
    yaml: "YAML excerpt",
    markdown: "Markdown excerpt",
    issue: "Generated issue",
    pull: "Generated pull request",
    comment: "Generated comment",
    review: "Generated review comment",
    discussion: "Generated discussion",
    diff: "Pull request diff",
    run: "Recorded run",
  };
  const EVIDENCE_FILE_KINDS = new Set(["yaml", "markdown"]);
  const EVIDENCE_PIN = /^https:\/\/github\.com\/[\w.-]+\/[\w.-]+\/blob\/([0-9a-f]{40})\/[^#?\s]+\?plain=1#L(\d+)(?:-L(\d+))?$/;
  // Generated items link the item itself: issue /issues/<n>; pull /pull/<n>; comment (issue or pull request conversation)
  // /issues|pull/<n>#issuecomment-<id>; review (pull request review comment) /pull/<n>#discussion_r<id>; discussion
  // /discussions/<n>, or a discussion comment /discussions/<n>#discussioncomment-<id>. [regex, link text]
  const GH = String.raw`^https:\/\/github\.com\/[\w.-]+\/[\w.-]+\/`;
  const EVIDENCE_ITEM = {
    issue: [new RegExp(`${GH}issues\\/(\\d+)$`), "issue"],
    pull: [new RegExp(`${GH}pull\\/(\\d+)$`), "pull request"],
    comment: [new RegExp(`${GH}(?:issues|pull)\\/(\\d+)#issuecomment-\\d+$`), "comment on"],
    review: [new RegExp(`${GH}pull\\/(\\d+)#discussion_r\\d+$`), "review comment on"],
    discussion: [new RegExp(`${GH}discussions\\/(\\d+)(?:#discussioncomment-\\d+)?$`), "discussion"],
  };
  // Light Markdown for one generated-item body line: heading, list, task box and quote markers, **bold**, `code`, [text](link)
  // as text. Builds DOM nodes (never innerHTML) so item text cannot inject markup.
  const evdMd = text => {
    const h = chromeElement;
    const ln = String(text || "");
    let m = /^(\s*)(#{1,6})\s+(.*)$/.exec(ln),
      cls = "evd-p",
      lead = "",
      body = ln;
    if (m) (cls = `evd-p evd-h${Math.min(m[2].length, 4)}`), (lead = m[1]), (body = m[3]);
    else if ((m = /^(\s*)[-*+]\s+\[([ xX])\]\s+(.*)$/.exec(ln))) (lead = `${m[1]}${m[2] === " " ? "☐" : "☑"} `), (body = m[3]);
    else if ((m = /^(\s*)[-*+]\s+(.*)$/.exec(ln))) (lead = `${m[1]}• `), (body = m[2]);
    else if ((m = /^(\s*)>\s?(.*)$/.exec(ln))) (cls = "evd-p evd-q"), (lead = m[1]), (body = m[2]);
    const kids = lead ? [lead] : [];
    for (const t of body.replace(/\[([^\]]+)\]\([^)]*\)/g, "$1").split(/(\*\*[^*]+\*\*|`[^`]+`)/)) {
      if (!t) continue;
      if (t.startsWith("**") && t.endsWith("**") && t.length > 4) kids.push(h("strong", {}, t.slice(2, -2)));
      else if (t.startsWith("`") && t.endsWith("`") && t.length > 2) kids.push(h("code", {}, t.slice(1, -1)));
      else kids.push(t.replace(/\\([\\`*_{}[\]()#+\-.!|>~])/g, "$1"));
    }
    return h("span", { class: cls }, ...(kids.length ? kids : [" "]));
  };
  let evidenceShow = null; // set by create(): opens the panel for a config and its trigger button
  const evidenceCfg = new WeakMap(); // button -> config, so a linked presenter or audience window opens the same panel
  // Validates an evidence config (throws "<who>: why"); shared by evidence() and aw nodes drawn with `evidence`.
  /** @param {CracktroDeck.Evidence} cfg @param {string} [who] */
  const evidenceCheck = (cfg, who = "CracktroDeck.evidence") => {
    const { kind, title, lines, first, mark = [], href } = cfg || /** @type {any} */ {};
    const fail = why => {
      throw new Error(`${who}: ${why}`);
    };
    if (!EVIDENCE_KINDS[kind]) fail(`unknown kind "${kind}" (${Object.keys(EVIDENCE_KINDS).join(", ")})`);
    if (!title) fail("title is required");
    if (!Array.isArray(lines) || !lines.length || lines.some(l => typeof l !== "string")) fail("lines must be a non-empty array of strings");
    if (!Number.isInteger(first) || first < 1) fail("first must be the 1-based line number of the first excerpt line");
    const last = first + lines.length - 1;
    if (mark.some(n => !Number.isInteger(n) || n < first || n > last)) fail(`mark lines must lie in ${first}-${last}`);
    if (!/^https:\/\//.test(href || "")) fail("href must be an https link to the source");
    const pinned = (src, l0, n) => {
      const pin = EVIDENCE_PIN.exec(src);
      if (!pin || +pin[2] !== l0 || +(pin[3] ?? pin[2]) !== l0 + n - 1) fail(`href must link lines L${l0}-L${l0 + n - 1} at a pinned commit (full SHA) in code view (?plain=1)`);
    };
    if (EVIDENCE_FILE_KINDS.has(kind)) pinned(href, first, lines.length);
    if (EVIDENCE_ITEM[kind] && !EVIDENCE_ITEM[kind][0].test(href)) fail(`href must link the generated ${kind} itself (${EVIDENCE_ITEM[kind][0].source})`);
    const { source, outcome } = cfg;
    if (outcome != null && (typeof outcome !== "string" || !outcome || !EVIDENCE_ITEM[kind])) fail("outcome is a short status string for generated items only");
    if (source) {
      if (!EVIDENCE_ITEM[kind]) fail(`source is only for generated items (${Object.keys(EVIDENCE_ITEM).join(", ")})`);
      const { lines: sl, first: sf, mark: sm = [] } = source;
      if (!Array.isArray(sl) || !sl.length || sl.some(l => typeof l !== "string") || !Number.isInteger(sf) || sf < 1) fail("source needs lines and a 1-based first line");
      if (sm.some(n => !Number.isInteger(n) || n < sf || n > sf + sl.length - 1)) fail(`source mark lines must lie in ${sf}-${sf + sl.length - 1}`);
      pinned(source.href, sf, sl.length);
    }
  };
  /** @param {CracktroDeck.Evidence} cfg */
  const evidence = cfg => {
    evidenceCheck(cfg);
    const { kind } = cfg;
    const b = chromeElement("button", {
      class: "evb",
      type: "button",
      "aria-haspopup": "dialog",
      "aria-label": "Show evidence",
      title: `Show evidence: ${EVIDENCE_KINDS[kind]}`,
      onclick: e => (e.stopPropagation(), evidenceShow?.(cfg, b)),
    });
    evidenceCfg.set(b, cfg);
    b.append(strokeIcon({ "aria-hidden": "true" }, path("M14 3H7a2 2 0 0 0-2 2v14a2 2 0 0 0 2 2h10a2 2 0 0 0 2-2V8zM14 3v5h5"), path("m10 12-2 2 2 2M14 12l2 2-2 2")));
    return b;
  };

  // Math: math(src) renders a small AsciiMath-style formula as native MathML (no library, no network). mathParse turns
  // the source into a tree of [tag, ...children] arrays: numbers become <mn>, words <mi> (Greek names such as lambda,
  // mu or rho become their letters), "quoted text" <mtext>, other symbols <mo> (* is a centred dot, xx a times sign,
  // <= >= != ~~ -> => +- their glyphs). a/b is a fraction, x_i and x^2 are scripts (sum and prod take limits below and
  // above), sqrt x is a root, and ( ) [ ] { } group; a group that is a fraction operand, a script or a root argument
  // drops its brackets. explain(cfg) returns a button that opens the math behind a number in the Show evidence panel.
  const MATH_NS = "http://www.w3.org/1998/Math/MathML";
  const MATH_TOKEN = /\s+|"[^"]*"|\d+(?:\.\d+)?|\.\d+|[A-Za-z]+|<=|>=|!=|~~|->|=>|\+-|\.\.\.|[^\s]/gu;
  const MATH_GREEK = Object.fromEntries(
    "alpha α beta β gamma γ delta δ epsilon ε zeta ζ eta η theta θ kappa κ lambda λ mu μ nu ν xi ξ pi π rho ρ sigma σ tau τ phi φ chi χ psi ψ omega ω Gamma Γ Delta Δ Theta Θ Lambda Λ Pi Π Sigma Σ Phi Φ Psi Ψ Omega Ω oo ∞ infty ∞"
      .split(" ")
      .flatMap((w, i, a) => (i % 2 ? [] : [[w, a[i + 1]]]))
  );
  const MATH_OP = { "*": "⋅", xx: "×", "-": "−", "<=": "≤", ">=": "≥", "!=": "≠", "~~": "≈", "->": "→", "=>": "⇒", "+-": "±", "...": "…" };
  const MATH_BIG = { sum: "∑", prod: "∏" };
  const MATH_OPEN = { "(": ")", "[": "]", "{": "}" };
  const MATH_CLOSE = new Set([")", "]", "}"]);
  /** @param {string} src @returns {any[]} */
  const mathParse = src => {
    if (typeof src !== "string" || !src.trim()) throw new Error("CracktroDeck.math: a formula is a non-empty string");
    const toks = (src.match(MATH_TOKEN) || []).filter(t => t.trim());
    let i = 0;
    const fail = why => {
      throw new Error(`CracktroDeck.math: ${why} in "${src}"`);
    };
    const row = ns => (ns.length === 1 ? ns[0] : ["mrow", ...ns]);
    // one operand: { n: node, bare?: node without its brackets, big?: a large operator taking limits }
    const simple = () => {
      const t = toks[i++];
      if (t == null) fail("the formula ends early");
      if (t in MATH_OPEN) {
        const inner = expr();
        if (toks[i++] !== MATH_OPEN[t]) fail(`missing "${MATH_OPEN[t]}"`);
        return { n: ["mrow", ["mo", t], ...inner, ["mo", MATH_OPEN[t]]], bare: row(inner) };
      }
      if (MATH_CLOSE.has(t) || t === "_" || t === "^" || t === "/") fail(`unexpected "${t}"`);
      if (t === "sqrt") {
        const a = simple();
        return { n: ["msqrt", a.bare ?? a.n] };
      }
      if (t[0] === '"') return { n: ["mtext", t.slice(1, -1)] };
      if (/^\.?\d/.test(t)) return { n: ["mn", t] };
      if (MATH_BIG[t]) return { n: ["mo", MATH_BIG[t]], big: true };
      if (MATH_OP[t]) return { n: ["mo", MATH_OP[t]] };
      if (/^[A-Za-z]+$/.test(t)) return { n: ["mi", MATH_GREEK[t] || t] };
      if (/^\p{L}$/u.test(t)) return { n: ["mi", t] };
      return { n: ["mo", t] };
    };
    const scripted = () => {
      const a = simple();
      let sub = null,
        sup = null;
      if (toks[i] === "_") (i++, (sub = simple()));
      if (toks[i] === "^") (i++, (sup = simple()));
      if (!sub && !sup) return a;
      const tag = a.big ? (sub && sup ? "munderover" : sub ? "munder" : "mover") : sub && sup ? "msubsup" : sub ? "msub" : "msup";
      return { n: [tag, a.n, ...[sub, sup].filter(Boolean).map(s => s.bare ?? s.n)] };
    };
    const expr = () => {
      const out = [];
      while (i < toks.length && !MATH_CLOSE.has(toks[i])) {
        let a = scripted();
        while (toks[i] === "/") {
          i++;
          const b = scripted();
          a = { n: ["mfrac", a.bare ?? a.n, b.bare ?? b.n] };
        }
        out.push(a.n);
      }
      return out;
    };
    const out = expr();
    if (i < toks.length) fail(`unexpected "${toks[i]}"`);
    return row(out);
  };
  const mathNode = n => {
    const el = document.createElementNS(MATH_NS, n[0]);
    for (const k of n.slice(1)) el.append(typeof k === "string" ? k : mathNode(k));
    return el;
  };
  /** @param {string} src @param {{ display?: boolean }} [o] */
  const math = (src, { display = false } = {}) => {
    const el = document.createElementNS(MATH_NS, "math");
    if (display) el.setAttribute("display", "block");
    el.setAttribute("alttext", src);
    el.append(mathNode(mathParse(src)));
    return el;
  };
  // A math config's formulas: a string, an array of strings, or a function returning either (called when the panel opens)
  const mathLines = m => {
    const v = typeof m === "function" ? m() : m;
    const ls = Array.isArray(v) ? v : [v];
    if (!ls.length || ls.some(l => typeof l !== "string" || !l.trim())) throw new Error("CracktroDeck.explain: math is a formula string or a non-empty array of them");
    return ls;
  };
  // Explanations use plain text with optional Markdown-style inline code spans; build nodes, never HTML.
  const evidenceText = text =>
    text.split(/(`[^`]+`)/g).map(part =>
      part.startsWith("`") && part.endsWith("`") ? chromeElement("code", { class: "evd-inline-code" }, part.slice(1, -1)) : part
    );
  const explainSteps = value => {
    const steps = typeof value === "function" ? value() : value;
    if (!Array.isArray(steps) || !steps.length) throw new Error("CracktroDeck.explain: steps must be a non-empty array");
    let hasMath = false;
    for (const step of steps) {
      if (!step || typeof step.text !== "string" || !step.text.trim()) throw new Error("CracktroDeck.explain: every step needs explanatory text");
      if (step.math != null) {
        for (const line of mathLines(step.math)) mathParse(line);
        hasMath = true;
      }
    }
    if (!hasMath) throw new Error("CracktroDeck.explain: steps must include at least one formula");
    return steps;
  };
  const explainStepNodes = steps =>
    chromeElement(
      "div",
      { class: "evd-steps" },
      explainSteps(steps).map(({ text, math: formulas }) =>
        chromeElement(
          "div",
          { class: "evd-step" },
          chromeElement("p", { class: "evd-note" }, evidenceText(text)),
          formulas != null ? chromeElement("div", { class: "evd-math" }, mathLines(formulas).map(line => math(line, { display: true }))) : null
        )
      )
    );
  /** @param {CracktroDeck.Explain} cfg @param {string} [who] */
  const explainCheck = (cfg, who = "CracktroDeck.explain") => {
    const { title, text, math: m, steps } = cfg || /** @type {any} */ {};
    if (typeof title !== "string" || !title.trim()) throw new Error(`${who}: title is required`);
    if (text != null && (typeof text !== "string" || !text.trim())) throw new Error(`${who}: text is a non-empty string`);
    if (steps != null && (m != null || text != null)) throw new Error(`${who}: steps cannot be combined with math or text`);
    if (steps == null && m == null && text == null) throw new Error(`${who}: needs math, text or steps`);
    if (steps != null && typeof steps !== "function") explainSteps(steps);
    if (m != null && typeof m !== "function") for (const l of mathLines(m)) mathParse(l);
  };
  /** @param {CracktroDeck.Explain} cfg */
  const explain = cfg => {
    explainCheck(cfg);
    if (cfg.math == null && cfg.steps == null) throw new Error("CracktroDeck.explain: math or formula steps are required");
    const b = chromeElement("button", {
      class: "evb evb-math",
      type: "button",
      "aria-haspopup": "dialog",
      "aria-label": `Show the math: ${cfg.title}`,
      title: `Show the math: ${cfg.title}`,
      onclick: e => (e.stopPropagation(), evidenceShow?.(cfg, b)),
    });
    evidenceCfg.set(b, cfg);
    b.append(strokeIcon({ "aria-hidden": "true" }, path("M18 5H6l6 7-6 7h12")));
    return b;
  };

  // Phone dialog: phone(cfg) opens a full-screen phone (GitHub app chat) showing one user message, e.g. the prompt that
  // started a workflow. The phone slides down over a blue-glow dot-grid backdrop and back up on close before detaching.
  // While open, the rest of the page is inert and a capturing keydown listener swallows deck keys (Esc closes, Tab cycles
  // its controls); the overlay stops click and touch propagation, so swipes and clicks never reach the deck.
  const phoneEl = chromeElement("div", { class: "awd", role: "dialog", "aria-modal": "true" });
  let phoneBack = null,
    phoneInert = [],
    phoneT = 0,
    phoneKeys = false;
  const phoneClose = () => {
    if (!phoneEl.classList.contains("on")) return;
    phoneEl.classList.remove("on");
    phoneT = setTimeout(() => phoneEl.remove(), 500);
    for (const el of phoneInert) el.inert = false;
    phoneInert = [];
    phoneBack?.focus?.();
  };
  /** @param {CracktroDeck.Phone} cfg */
  const phone = cfg => {
    const h = chromeElement;
    const { title, subtitle, chip, message, reply, label = "Message", time = "9:41" } = cfg || /** @type {any} */ {};
    if (!title) throw new Error("CracktroDeck.phone: title is required");
    if (typeof message !== "string" || !message) throw new Error("CracktroDeck.phone: message must be a non-empty string");
    if (!phoneKeys) {
      phoneKeys = true;
      phoneEl.addEventListener("click", e => (e.stopPropagation(), e.target === phoneEl && phoneClose()));
      for (const t of ["touchstart", "touchend"]) phoneEl.addEventListener(t, e => e.stopPropagation(), { passive: true });
      addEventListener(
        "keydown",
        e => {
          if (!phoneEl.classList.contains("on")) return;
          e.stopImmediatePropagation();
          if (e.key === "Escape") (e.preventDefault(), phoneClose());
          else if (e.key === "Tab") {
            const f = [...phoneEl.querySelectorAll("button, [tabindex='0']")],
              i = f.indexOf(document.activeElement);
            e.preventDefault();
            f[(i + (e.shiftKey ? -1 : 1) + f.length) % f.length]?.focus();
          }
        },
        true
      );
    }
    if (!phoneEl.classList.contains("on")) phoneBack = document.activeElement;
    phoneEl.setAttribute("aria-label", label);
    const close = h("button", { type: "button", class: "awd-x", "aria-label": "Close", "aria-keyshortcuts": "Escape", title: "Close (Esc)", onclick: phoneClose }, "Done");
    phoneEl.replaceChildren(
      h(
        "div",
        { class: "awd-ph" },
        h("div", { class: "awd-st", "aria-hidden": "true" }, h("span", {}, time), h("i", { class: "awd-di" }), h("span", { class: "awd-sig" }, "▂▄▆ ◔")),
        h("div", { class: "awd-nav" }, h("span", { class: "awd-bk", "aria-hidden": "true" }, "‹"), h("div", { class: "awd-tt" }, h("b", {}, title), subtitle ? h("small", {}, ` · ${subtitle}`) : null), close),
        h(
          "div",
          { class: "awd-chat", tabindex: "0", role: "region", "aria-label": label },
          h("div", { class: "awd-me" }, chip ? h("span", { class: "awd-chip" }, chip) : null, message),
          reply ? h("div", { class: "awd-bot" }, h("span", { class: "awd-av" }, reply.avatar ?? "✦"), h("div", {}, h("b", {}, reply.name ?? "Copilot"), h("p", {}, reply.text))) : null
        ),
        h("i", { class: "awd-home" })
      )
    );
    clearTimeout(phoneT);
    if (!phoneEl.classList.contains("on")) {
      phoneInert = [...document.body.children].filter(el => el instanceof HTMLElement).filter(el => el !== phoneEl && !el.inert);
      for (const el of phoneInert) el.inert = true;
    }
    document.body.append(phoneEl);
    phoneEl.offsetWidth; // commit the off-screen state so the phone slides down
    phoneEl.classList.add("on");
    close.focus({ preventScroll: true });
    return phoneClose;
  };
  phone.close = phoneClose;
  phone.isOpen = () => phoneEl.classList.contains("on");

  // Fallbacks for decks that omit a theme, band label or sound service.
  // pattern: "grid" | "dots" | "cross" | "lines" | "none"; glow scales the drifting glows (0 hides them); drift scales their speed.
  const DEFAULT_THEME = {
    base: [13, 17, 23],
    pal: ["#0d419d", "#5a32a3", "#196c2e", "#0a8a2e"],
    grid: [240, 246, 252, 0.028, 0.07],
    ang: 0,
    cell: 32,
    accent: ["#79c0ff", "#4493f8", "#cae8ff", "#0d419d"],
    prog: [0],
    pattern: "grid",
    glow: 1,
    drift: 1,
  };
  // create({ scheme: "light" }) starts every band from this instead: a pale canvas, a dark pattern, glows that tint by
  // multiplying (additive glows cannot darken a light base) and Primer light accents. Glow and pattern stay faint so
  // muted #59636e text keeps 4.5:1 where every glow and a major line overlap. Light mode (scheme "light", scheme "auto"
  // under prefers-color-scheme: light, or a skin with scheme "light") shows every band light: a band authored dark gets
  // its config.lightThemes[group] variant over one derived by autoLight below.
  const LIGHT_THEME = {
    ...DEFAULT_THEME,
    base: [246, 248, 250],
    pal: ["#80ccff", "#d8b9ff", "#6fdd8b", "#4ac26b"],
    grid: [31, 35, 40, 0.03, 0.05],
    glow: 0.5,
    accent: ["#0969da", "#218bff", "#0550ae", "#ddf4ff"],
    light: true,
    blend: "multiply",
  };
  const SCHEMES = { dark: DEFAULT_THEME, light: LIGHT_THEME };
  // Colour math for derived light bands and the deck colours they adjust: [r, g, b] in 0..255.
  const hexRgb = hex => {
    let s = String(hex).replace("#", "");
    if (s.length < 6) s = [...s].map(c => c + c).join("");
    return [0, 2, 4].map(i => parseInt(s.slice(i, i + 2), 16));
  };
  const rgbHex = rgb => "#" + rgb.map(v => Math.round(Math.min(255, Math.max(0, v))).toString(16).padStart(2, "0")).join("");
  const luminance = rgb =>
    rgb.reduce((y, v, i) => {
      const c = v / 255;
      return y + [0.2126, 0.7152, 0.0722][i] * (c <= 0.04045 ? c / 12.92 : ((c + 0.055) / 1.055) ** 2.4);
    }, 0);
  const rgbHsl = ([r, g, b]) => {
    [r, g, b] = [r / 255, g / 255, b / 255];
    const max = Math.max(r, g, b), min = Math.min(r, g, b), l = (max + min) / 2, d = max - min;
    if (!d) return [0, 0, l];
    const s = d / (1 - Math.abs(2 * l - 1));
    const h = max === r ? ((g - b) / d + 6) % 6 : max === g ? (b - r) / d + 2 : (r - g) / d + 4;
    return [h * 60, s, l];
  };
  const hslRgb = (h, s, l) => {
    const c = (1 - Math.abs(2 * l - 1)) * s, x = c * (1 - Math.abs(((h / 60) % 2) - 1)), m = l - c / 2;
    const [r, g, b] = h < 60 ? [c, x, 0] : h < 120 ? [x, c, 0] : h < 180 ? [0, c, x] : h < 240 ? [0, x, c] : h < 300 ? [x, 0, c] : [c, 0, x];
    return [r, g, b].map(v => Math.round((v + m) * 255));
  };
  // The colour of the same hue and saturation whose luminance is nearest y (HSL lightness, searched by bisection).
  const withLuminance = (rgb, y) => {
    const [h, s] = rgbHsl(rgb);
    let lo = 0, hi = 1;
    for (let i = 0; i < 24; i++) {
      const mid = (lo + hi) / 2;
      if (luminance(hslRgb(h, s, mid)) < y) lo = mid;
      else hi = mid;
    }
    return hslRgb(h, s, hi);
  };
  // Mirror a colour between a dark and a light canvas: same hue and saturation, with its contrast against black carried
  // over to white ((Y + 0.05) / 0.05 = 1.05 / (Y' + 0.05)), so text that read on a dark band reads as well on a light one.
  const mirrorRgb = rgb => withLuminance(rgb, 0.0525 / (luminance(rgb) + 0.05) - 0.05);
  const atLeast = (rgb, y) => (luminance(rgb) >= y ? rgb : withLuminance(rgb, y));
  const atMost = (rgb, y) => (luminance(rgb) <= y ? rgb : withLuminance(rgb, y));
  // The light variant of a dark band theme: mirrored colours on a canvas at least as pale as LIGHT_THEME's, pastel glows
  // that multiply, a dark pattern no stronger than LIGHT_THEME's (dots and cross marks are larger, so fainter), and
  // accents dark enough for 4.5:1 on white (accent[3], a dark theme's deep tone, becomes a pale one like LIGHT_THEME's).
  const autoLight = th => {
    const t = { ...DEFAULT_THEME, ...th };
    const big = t.pattern === "dots" || t.pattern === "cross";
    const hex = (c, f) => (/^#(?:[0-9a-f]{3}){1,2}$/i.test(c) ? rgbHex(f(mirrorRgb(hexRgb(c)))) : c);
    const accent = t.accent.map((c, i) => hex(c, rgb => (i < 3 ? atMost(rgb, 1.05 / 4.5 - 0.05) : atLeast(rgb, 0.6))));
    return {
      ...t,
      base: atLeast(mirrorRgb(t.base), luminance(LIGHT_THEME.base)),
      pal: t.pal.map(c => hex(c, rgb => atLeast(rgb, 0.5))),
      grid: [31, 35, 40, Math.min(t.grid[3], LIGHT_THEME.grid[3]), Math.min(t.grid[4], big ? 0.02 : LIGHT_THEME.grid[4])],
      glow: (t.glow ?? 1) * 0.5,
      accent,
      light: true,
      blend: "multiply",
    };
  };
  // Machado et al. (2009), full-severity linear-sRGB simulation matrices. Redistribute the lost
  // signal into the remaining channels (not a simulation filter), then retain the source luminance.
  const VISION = {
    protan: [[0.152286, 1.052583, -0.204868], [0.114503, 0.786281, 0.099216], [-0.003882, -0.048116, 1.051998]],
    deutan: [[0.367322, 0.860646, -0.227968], [0.280085, 0.672501, 0.047413], [-0.011820, 0.042940, 0.968881]],
    tritan: [[1.255528, -0.076749, -0.178779], [-0.078411, 0.930809, 0.147602], [0.004733, 0.691367, 0.303900]],
  };
  const visionRgb = (rgb, family) => {
    const linear = rgb.map(v => v / 255 <= 0.04045 ? v / 255 / 12.92 : ((v / 255 + 0.055) / 1.055) ** 2.4);
    const error = VISION[family].map((row, i) => linear[i] - row.reduce((sum, n, j) => sum + n * linear[j], 0));
    const correction = family === "tritan" ? [error[0] + 0.7 * error[2], error[1] + 0.7 * error[2], 0] :
      [0, error[1] + 0.7 * error[0], error[2] + 0.7 * error[0]];
    const adjusted = linear.map((v, i) => {
      const c = Math.max(0, Math.min(1, v + correction[i]));
      return 255 * (c <= 0.0031308 ? 12.92 * c : 1.055 * c ** (1 / 2.4) - 0.055);
    });
    return withLuminance(adjusted, luminance(rgb));
  };
  const visionTheme = (th, family) => {
    const hex = c => /^#(?:[0-9a-f]{3,4}|[0-9a-f]{6}|[0-9a-f]{8})$/i.test(c) ?
      rgbHex(visionRgb(hexRgb(c), family)) + (c.length === 9 ? c.slice(7) : c.length === 5 ? c[4].repeat(2) : "") : c;
    return {
      ...th, base: visionRgb(th.base, family), pal: th.pal.map(hex), accent: th.accent.map(hex),
      grid: [...visionRgb(th.grid.slice(0, 3), family), ...th.grid.slice(3)],
      ...(th.wash ? { wash: th.wash.map(hex) } : {}),
    };
  };
  // Built-in skins (CracktroDeck.skins): data a deck lists in config.skins like its own, e.g.
  // `skins: { github: CracktroDeck.skins.github }`. `github` is the GitHub Universe 2026 light look from the factory
  // mindset deck (githubnext/the-factory-mindset), with a Primer dark counterpart. Both are flat, with regular-weight
  // type, outlined band-header tiles and GitHub green. --gh-* hue tokens suit strokes, fills and large headings
  // (>= 3:1 on the canvas); --gh-*-ink tokens are the same hues at >= 4.5:1 for small text; --gh-muted and --gh-rule
  // are decorative greys, never text.
  const GITHUB_SKIN = {
    title: "GitHub",
    summary: "GitHub Universe light and Primer dark: flat canvas, regular type and GitHub green",
    dark: {
      base: [13, 17, 23], pattern: "none", glow: 0, drift: 0,
      accent: ["#3fb950", "#2ea043", "#56d364", "#163820"],
    },
    light: {
      base: [241, 245, 242], pal: ["#dcf5e3", "#e6efff", "#ece6ff", "#ffe2f3"], grid: [0, 0, 0, 0, 0],
      pattern: "none", glow: 0, drift: 0, accent: ["#08872b", "#0fbf3e", "#087f2a", "#dcf5e3"],
    },
    tokens: {
      "--ui-accent": "#3fb950",
      "--surface": "#0d1117",
      "--gh-canvas": "#0d1117", "--gh-ink": "#f0f6fc", "--gh-ink-2": "#c9d1d9", "--gh-ink-3": "#9198a1",
      "--gh-muted": "#6e7681", "--gh-rule": "#3d444d",
      "--gh-green": "#3fb950", "--gh-green-ink": "#56d364", "--gh-blue": "#58a6ff", "--gh-blue-ink": "#79c0ff",
      "--gh-purple": "#a371f7", "--gh-purple-ink": "#d2a8ff", "--gh-pink": "#db61a2", "--gh-pink-ink": "#ff9bce",
      "--gh-orange": "#f0883e", "--gh-orange-ink": "#ffa657", "--gh-mustard": "#d29922", "--gh-mustard-ink": "#e3b341",
    },
    lightTokens: {
      "--ui-accent": "#08872b",
      "--surface": "#f1f5f2",
      "--gh-canvas": "#f1f5f2", "--gh-ink": "#000000", "--gh-ink-2": "#424a53", "--gh-ink-3": "#59636e",
      "--gh-muted": "#b0bac1", "--gh-rule": "#d9d9d9",
      "--gh-green": "#08872b", "--gh-green-ink": "#087f2a", "--gh-blue": "#168ffb", "--gh-blue-ink": "#004fa4",
      "--gh-purple": "#583af7", "--gh-purple-ink": "#583af7", "--gh-pink": "#f73678", "--gh-pink-ink": "#cb2c62",
      "--gh-orange": "#e96e12", "--gh-orange-ink": "#b44d00", "--gh-mustard": "#bba00a", "--gh-mustard-ink": "#7f6d07",
    },
    type: {
      sans: '"Mona Sans", -apple-system, "Segoe UI", sans-serif',
      display: '"Mona Sans", -apple-system, "Segoe UI", sans-serif',
      mono: '"Monaspace Neon", ui-monospace, Menlo, monospace',
    },
    css: `
      html, body { background: var(--gh-canvas); }
      html[data-scheme="light"] body.light, body:not(.light) { color: var(--gh-ink); }
      .stage .ch { font-variation-settings: "wght" 400, "wdth" 100; }
      html[data-scheme="light"] body.light .l-grad .ch { background-image: linear-gradient(var(--lg, var(--gh-ink)), var(--lg, var(--gh-ink))); }
      html[data-scheme="light"] body.light .kicker { color: var(--gh-ink); font-weight: 400; letter-spacing: .14em; }
      .bh-head h2 { font-size: 140px; line-height: 1.04; letter-spacing: -0.035em; }
      html[data-scheme="light"] body.light .bh .l-grad .ch { background-image: linear-gradient(var(--gh-ink), var(--gh-ink)); }
      html[data-scheme="light"] body.light .bh-head h2 > .l-grad:not(:first-child):last-child .ch { background-image: linear-gradient(var(--bh), var(--bh)); }
      html[data-scheme="light"] body.light .bh-sub, body:not(.light) .bh-sub { color: var(--gh-ink-2); font-variation-settings: "wght" 400, "wdth" 100; }
      body.light .bh-q { border-left-width: 2px; color: var(--bh2); font-variation-settings: "wght" 400, "wdth" 100; }
      body.light .bh-mrow.on i:not(.hd) { box-shadow: none; }
      body.light .bh-mrow i { border-radius: 0; }
      html[data-scheme="light"] body.light .bh-row li, body:not(.light) .bh-row li { border: 2px solid var(--gh-ink); border-radius: 12px; background: transparent; }
      html[data-scheme="light"] body.light .bh-row li:hover, body:not(.light) .bh-row li:hover { border-color: var(--bh); background: transparent; }
      body.light .bh-t { font-variation-settings: "wght" 400, "wdth" 100; }
      body.light .bh-n { color: var(--bh2); font-weight: 400; }
    `,
    sound: { wave: "sine", echo: 0.4 },
  };
  /** @type {CracktroDeck.Skin} */
  const ACADEMIC_SKIN = {
    title: "Academic",
    summary: "White slides, navy serif headings and understated references for research talks",
    scheme: "light",
    light: {
      base: [255, 255, 255], pattern: "none", glow: 0, drift: 0,
      accent: ["#234675", "#41618b", "#18365f", "#eaf0f8"],
    },
    lightTokens: {
      "--surface": "#ffffff", "--ui-accent": "#234675",
      "--academic-ink": "#182230", "--academic-navy": "#18365f",
      "--academic-muted": "#4c5868", "--academic-rule": "#c7d0de",
    },
    type: {
      display: 'Georgia, "Times New Roman", serif',
      sans: 'system-ui, "Segoe UI", sans-serif',
    },
    css: `
      html, body { background: var(--surface); }
      body.light { color: var(--academic-ink); }
      .stage .l-grad .ch { background-image: linear-gradient(var(--academic-navy), var(--academic-navy)); }
      .bh-head h2 { font-size: 122px; line-height: 1.05; letter-spacing: -.025em; }
      body.light .bh-sub { color: var(--academic-muted); }
      body.light .bh-row li { border-radius: 0; border-top-width: 2px; }
      .cr-bib-footer { border-top: 1px solid var(--academic-rule); }
      .cr-cite { color: var(--academic-navy); background: transparent; }
    `,
    sound: { music: false, volume: 0, ui: 0 },
  };
  // Dracula for code demos: the Dracula dark palette, and a white light variant with the Alucard hues. Code panels
  // (ansi, kinetic) stay Dracula dark in both schemes. Every --dracula-<hue> token is >= 4.5:1 on its scheme's canvas,
  // and every ANSI hue is >= 4.5:1 on the #282a36 panel; --dracula-line and --dracula-comment are decorative only.
  /** @type {CracktroDeck.Skin} */
  const DRACULA_SKIN = {
    title: "Dracula",
    summary: "Dracula dark and a white Alucard light for code demos: vibrant syntax, editor windows and device frames",
    dark: {
      base: [40, 42, 54], pal: ["#bd93f9", "#ff79c6", "#8be9fd", "#50fa7b"], pattern: "none", glow: 0.35, drift: 0,
      accent: ["#bd93f9", "#ff79c6", "#bd93f9", "#44475a"],
    },
    light: {
      base: [255, 255, 255], pal: ["#eee8ff", "#ffe3f0", "#e0f4fb", "#e3f6df"], grid: [0, 0, 0, 0, 0],
      pattern: "none", glow: 0, drift: 0, accent: ["#644ac9", "#a3144d", "#644ac9", "#eee8ff"],
    },
    tokens: {
      "--ui-accent": "#bd93f9", "--surface": "#282a36",
      "--dracula-canvas": "#282a36", "--dracula-panel": "#21222c", "--dracula-line": "#44475a",
      "--dracula-ink": "#f8f8f2", "--dracula-ink-2": "#bcc2e0", "--dracula-ink-3": "#a4acd4", "--dracula-comment": "#6272a4",
      "--dracula-purple": "#bd93f9", "--dracula-pink": "#ff79c6", "--dracula-cyan": "#8be9fd", "--dracula-green": "#50fa7b",
      "--dracula-orange": "#ffb86c", "--dracula-yellow": "#f1fa8c", "--dracula-red": "#ff5555",
    },
    lightTokens: {
      "--ui-accent": "#644ac9", "--surface": "#ffffff",
      "--dracula-canvas": "#ffffff", "--dracula-panel": "#f4f4f8", "--dracula-line": "#dcdce8",
      "--dracula-ink": "#1f1f1f", "--dracula-ink-2": "#3b3b4f", "--dracula-ink-3": "#55557a", "--dracula-comment": "#b0b0c8",
      "--dracula-purple": "#644ac9", "--dracula-pink": "#a3144d", "--dracula-cyan": "#036a96", "--dracula-green": "#14710a",
      "--dracula-orange": "#a34d14", "--dracula-yellow": "#846e15", "--dracula-red": "#cb3a2a",
    },
    type: {
      mono: '"JetBrains Mono", "Fira Code", "Cascadia Code", ui-monospace, Menlo, Consolas, monospace',
    },
    css: `
      html, body, html[data-scheme="light"], html[data-scheme="light"] body { background: var(--dracula-canvas); }
      html[data-scheme="light"] body.light, body:not(.light) { color: var(--dracula-ink); }
      html[data-scheme="light"] body.light .stage .l-grad .ch, body:not(.light) .stage .l-grad .ch {
        background-image: linear-gradient(90deg, var(--dracula-purple), var(--dracula-pink)); }
      html[data-scheme="light"] body.light .kicker, body:not(.light) .kicker { color: var(--dracula-pink); }
      html[data-scheme="light"] body.light .bh-sub, body:not(.light) .bh-sub { color: var(--dracula-ink-2); }
      html[data-scheme="light"] body.light .bh-row li, body:not(.light) .bh-row li { border: 2px solid var(--dracula-line); border-radius: 14px; }
      html[data-scheme="light"] body.light .bh-row li:hover, body:not(.light) .bh-row li:hover { border-color: var(--dracula-purple); }
      .cr-ansi { --cr-ansi-0: #44475a; --cr-ansi-1: #ff5555; --cr-ansi-2: #50fa7b; --cr-ansi-3: #f1fa8c; --cr-ansi-4: #bd93f9;
        --cr-ansi-5: #ff79c6; --cr-ansi-6: #8be9fd; --cr-ansi-7: #f8f8f2; --cr-ansi-8: #8490c4; --cr-ansi-9: #ff6e6e;
        --cr-ansi-10: #69ff94; --cr-ansi-11: #ffffa5; --cr-ansi-12: #d6acff; --cr-ansi-13: #ff92df; --cr-ansi-14: #a4ffff;
        --cr-ansi-15: #ffffff; --cr-ansi-fgd: #f8f8f2; --cr-ansi-bgd: #282a36; border-color: #44475a; }
      .cr-ansi mark.cr-ansi-l { background: #44475a; border-left-color: #ff79c6; }
      .cr-ansi .cr-ansi-n { color: #6272a4; }
      .kn { --kn-accent: #ff79c6; --kn-line: #44475a; --kn-panel: #282a36; }
      .kn-panel, .kn-label { color: #f8f8f2; }
      .kn-title { background: #21222c; color: #a4acd4; }
      .kn-n, .kn-time { color: #6272a4; }
      .kn-mark { background: #44475a; }
      .kn-node { background: #21222c; color: #f8f8f2; }
      .kn-node small { color: #a4acd4; }
      .kn-lit { box-shadow: 0 0 0 5px #ff79c633; }
      .kn-label { background: #282a36; }
      .kn-note { background: #f8f8f2; color: #282a36; }
      .kn-packet { background: #bd93f9; color: #282a36; }
    `,
    sound: { wave: "triangle", echo: 0.3 },
  };
  // Life-science, medical and chemistry talks: a white, figure-ready stage that matches plots exported from Prism, R or
  // matplotlib, Helvetica/Arial type and ink axes as journal figure guides ask, the Okabe-Ito colour-blind-safe set
  // (Wong 2011) as --sci-* hues for marks with --sci-*-ink variants at >= 4.5:1 for text, viridis and blue-grey-
  // vermillion scales, a math font for MathML, booktabs tables, figure captions and baseline-neutral sub/superscripts.
  /** @type {CracktroDeck.Skin} */
  const SCIENCE_SKIN = {
    title: "Science",
    summary: "White figure-ready slides, Helvetica type, colour-blind-safe data hues and math type for life-science talks",
    scheme: "light",
    light: {
      base: [255, 255, 255], pattern: "none", glow: 0, drift: 0,
      accent: ["#0072b2", "#56b4e9", "#005a8c", "#e6f2fa"],
    },
    lightTokens: {
      "--surface": "#ffffff", "--ui-accent": "#005a8c",
      "--sci-ink": "#111418", "--sci-ink-2": "#3d4550", "--sci-muted": "#5b6470", "--sci-accent": "#005a8c",
      "--sci-axis": "#1a1a1a", "--sci-grid": "#e6e8eb", "--sci-rule": "#c9ced6", "--sci-band": "#0072b22e",
      "--sci-black": "#000000",
      "--sci-blue": "#0072b2", "--sci-blue-ink": "#0072b2", "--sci-vermillion": "#d55e00", "--sci-vermillion-ink": "#c05500",
      "--sci-green": "#009e73", "--sci-green-ink": "#008561", "--sci-purple": "#cc79a7", "--sci-purple-ink": "#a26085",
      "--sci-sky": "#56b4e9", "--sci-sky-ink": "#3b7ba0", "--sci-orange": "#e69f00", "--sci-orange-ink": "#9c6c00",
      "--sci-yellow": "#f0e442", "--sci-yellow-ink": "#7d7722",
      "--sci-c1": "#0072b2", "--sci-c2": "#d55e00", "--sci-c3": "#009e73", "--sci-c4": "#cc79a7", "--sci-c5": "#56b4e9", "--sci-c6": "#e69f00",
      "--sci-sequential": "linear-gradient(90deg, #440154, #3b528b, #21918c, #5ec962, #fde725)",
      "--sci-diverging": "linear-gradient(90deg, #0072b2, #f2f2f2, #d55e00)",
      "--sci-math": '"STIX Two Math", "Cambria Math", "Latin Modern Math", "STIXGeneral", math, serif',
    },
    type: {
      display: '"Helvetica Neue", Helvetica, Arial, "Liberation Sans", sans-serif',
      sans: '"Helvetica Neue", Helvetica, Arial, "Liberation Sans", sans-serif',
      mono: 'ui-monospace, Menlo, Consolas, "Liberation Mono", monospace',
      features: '"tnum", "lnum"',
    },
    css: `
      html, body { background: var(--surface); }
      body.light { color: var(--sci-ink); }
      .stage .l-grad .ch { background-image: linear-gradient(var(--sci-ink), var(--sci-ink)); }
      body.light .kicker { color: var(--sci-accent); font-family: var(--sans); font-weight: 600; letter-spacing: .08em; }
      .bh-head h2 { font-size: 118px; line-height: 1.05; letter-spacing: -.02em; }
      body.light .bh-sub { color: var(--sci-ink-2); }
      body.light .bh-row li { border-radius: 0; border-top-width: 2px; }
      .stage math, .evd-math math { font-family: var(--sci-math); }
      .stage math[display="block"] { margin: .4em 0; }
      .stage sub, .stage sup { line-height: 0; }
      .stage figcaption { color: var(--sci-ink-2); font-size: .72em; line-height: 1.35; }
      .stage figcaption > :is(b, strong):first-child { color: var(--sci-ink); }
      .stage table { border-collapse: collapse; border-top: 2px solid var(--sci-axis); border-bottom: 2px solid var(--sci-axis); font-variant-numeric: tabular-nums lining-nums; }
      .stage thead th { border-bottom: 1px solid var(--sci-axis); font-weight: 600; text-align: left; }
      .stage :is(th, td) { padding: .3em .8em; border-left: 0; border-right: 0; }
      .cr-bib-footer { border-top: 1px solid var(--sci-rule); }
      .cr-cite { color: var(--sci-accent); background: transparent; }
    `,
    sound: { music: false, volume: 0, ui: 0 },
  };
  // Product, sales and executive reviews: a white, print-safe stage with bold sans headings, tabular figures and KPI
  // tokens. --biz-up, --biz-down and --biz-warn are >= 4.5:1 on white for deltas and status; --biz-blue is for fills;
  // --biz-rule, --biz-tint and --biz-highlight are decorative backgrounds, never text.
  /** @type {CracktroDeck.Skin} */
  const BUSINESS_SKIN = {
    title: "Business",
    summary: "White slides, bold sans headings, tabular figures and KPI colours for product, sales and executive reviews",
    scheme: "light",
    light: {
      base: [255, 255, 255], pattern: "none", glow: 0, drift: 0,
      accent: ["#1570ef", "#0b4fa3", "#0a3d82", "#eaf2fd"],
    },
    lightTokens: {
      "--surface": "#ffffff", "--ui-accent": "#1570ef",
      "--biz-ink": "#101828", "--biz-ink-2": "#344054", "--biz-muted": "#475467", "--biz-rule": "#d0d5dd",
      "--biz-accent": "#0b4fa3", "--biz-blue": "#1570ef", "--biz-tint": "#eaf2fd", "--biz-highlight": "#fef0c7",
      "--biz-up": "#067647", "--biz-down": "#b42318", "--biz-warn": "#93370d",
    },
    type: {
      display: '"Segoe UI", system-ui, -apple-system, "Helvetica Neue", Arial, sans-serif',
      sans: '"Segoe UI", system-ui, -apple-system, "Helvetica Neue", Arial, sans-serif',
    },
    css: `
      html, body { background: var(--surface); }
      body.light { color: var(--biz-ink); }
      .stage { font-variant-numeric: lining-nums tabular-nums; }
      .stage h2 { font-weight: 700; letter-spacing: -.02em; }
      .stage .l-grad .ch { background-image: linear-gradient(var(--biz-ink), var(--biz-ink)); }
      body.light .kicker { font-family: var(--sans); font-weight: 600; letter-spacing: .1em; color: var(--biz-accent); }
      body.light .cr-lede { color: var(--biz-ink-2); }
      .bh-head h2 { font-size: 128px; line-height: 1.04; letter-spacing: -.03em; }
      body.light .bh-sub { color: var(--biz-muted); }
      body.light .bh-q { color: var(--biz-ink-2); }
      body.light .bh-row li { border: 1px solid var(--biz-rule); border-top: 4px solid var(--bh); border-radius: 10px; background: var(--surface); box-shadow: 0 1px 3px rgba(16, 24, 40, .08); }
      .cr-bib-footer { border-top: 1px solid var(--biz-rule); }
      .cr-cite { color: var(--biz-accent); background: transparent; }
    `,
    sound: { music: false, volume: 0.5, ui: 0.5 },
  };
  const PRESENTATION_SKINS = {
    editorial: {
      title: "Editorial",
      summary: "Italic headlines, oxblood rules and warm newsprint for essays and interviews",
      scheme: "light",
      light: {
        base: [255, 248, 235], pattern: "none", glow: 0, drift: 0,
        accent: ["#9d233d", "#68182c", "#831c35", "#f9e3de"],
      },
      lightTokens: { "--surface": "#fff8eb", "--ui-accent": "#831c35" },
      type: { display: '"Bodoni MT", Didot, "Times New Roman", serif', sans: 'Georgia, Cambria, serif' },
      css: `
        html, body { background: var(--surface); }
        .stage :is(h1, h2) { font-style: italic; font-weight: 400; letter-spacing: -.035em; }
        .bh-head h2 { font-size: 132px; line-height: 1.04; }
        body.light .stage .l-grad .ch { background-image: linear-gradient(#391b20, #391b20); }
        body.light .kicker { color: var(--ui-accent); font: bold 24px/1.2 Georgia, serif; letter-spacing: .16em; }
        body.light .bh-row li { background: transparent; border: 0; border-top: 6px double var(--bh); border-radius: 0; }
        .cr-bib-footer { border-top: 3px double var(--ui-accent); }
      `,
      sound: { music: false, ui: 0.4 },
    },
    fieldbook: {
      title: "Fieldbook",
      summary: "Typewriter headings and a survey grid for field reports and expedition logs",
      scheme: "light",
      light: {
        base: [245, 250, 236], pattern: "cross", cell: 42, grid: [42, 86, 57, .012, .024], glow: 0, drift: 0,
        accent: ["#316345", "#193f32", "#235138", "#deedda"],
      },
      lightTokens: { "--surface": "#f5faec", "--ui-accent": "#235138" },
      type: { display: '"Courier New", Courier, monospace', sans: '"Trebuchet MS", system-ui, sans-serif' },
      css: `
        html, body { background: var(--surface); }
        .stage :is(h1, h2) { font-weight: 700; letter-spacing: -.055em; }
        .bh-head h2 { font-size: 110px; line-height: 1.06; }
        body.light .stage .l-grad .ch { background-image: linear-gradient(#193f32, #193f32); }
        body.light .kicker { color: var(--ui-accent); font-family: var(--display); font-weight: 700; }
        body.light .bh-row li { border: 2px dashed var(--bh); border-radius: 0; background: var(--surface); }
        .stage figcaption { font-family: var(--mono); font-variant-numeric: tabular-nums; }
      `,
      sound: { music: false, echo: 0 },
    },
    workshop: {
      title: "Workshop",
      summary: "Rounded lettering, violet dot paper and note cards for hands-on classes",
      scheme: "light",
      light: {
        base: [250, 247, 255], pattern: "dots", cell: 26, grid: [96, 56, 159, .022, .04], glow: 0, drift: 0,
        accent: ["#713abb", "#432075", "#572395", "#eee3ff"],
      },
      lightTokens: { "--surface": "#faf7ff", "--ui-accent": "#572395" },
      type: { display: 'ui-rounded, "Arial Rounded MT Bold", "Mona Sans", system-ui, sans-serif', weight: 500 },
      css: `
        html, body { background: var(--surface); }
        .stage :is(h1, h2) { font-weight: 800; letter-spacing: -.03em; }
        .stage .ch { font-variation-settings: "wght" 800, "wdth" 105; }
        .bh-head h2 { font-size: 124px; line-height: 1.04; }
        body.light .stage .l-grad .ch { background-image: linear-gradient(#432075, #572395); }
        body.light .kicker { color: var(--ui-accent); font-family: var(--display); font-weight: 750; text-transform: none; letter-spacing: .015em; }
        body.light .bh-row li { border: 3px solid var(--bh); border-radius: 32px; box-shadow: 6px 6px #d9c4fb; }
      `,
      sound: { music: false, wave: "triangle", echo: 0.25 },
    },
    poster: {
      title: "Poster",
      summary: "Heavy condensed headlines and vermilion blocks for launches and rally talks",
      scheme: "light",
      light: {
        base: [255, 245, 237], pattern: "none", glow: 0, drift: 0,
        accent: ["#c53110", "#871e06", "#a5270b", "#ffdfce"],
      },
      lightTokens: { "--surface": "#fff5ed", "--ui-accent": "#a5270b" },
      type: { display: 'Impact, "Arial Narrow", "Mona Sans", sans-serif', width: 85 },
      css: `
        html, body { background: var(--surface); }
        .stage :is(h1, h2) { text-transform: uppercase; font-weight: 900; letter-spacing: -.04em; }
        .stage .ch { font-variation-settings: "wght" 900, "wdth" var(--wdth); }
        .bh-head h2 { font-size: 108px; line-height: .98; }
        body.light .stage .l-grad .ch { background-image: linear-gradient(#161411, #161411); }
        body.light .kicker { color: var(--ui-accent); font-family: var(--display); font-weight: 900; letter-spacing: .04em; border-left: .7em solid; padding-left: .4em; }
        body.light .bh-row li { border: 3px solid #161411; border-radius: 0; box-shadow: 8px 8px var(--bh); }
      `,
      sound: { wave: "triangle", echo: 0, detune: 0 },
    },
    gallery: {
      title: "Gallery",
      summary: "Fine sans titles, spaced captions and hairline frames for photography and portfolios",
      dark: {
        base: [15, 14, 18], pattern: "none", glow: 0, drift: 0,
        accent: ["#e9c68e", "#fff1d6", "#f5dcb4", "#3d2c19"],
      },
      light: {
        base: [249, 249, 248], pattern: "none", glow: 0, drift: 0,
        accent: ["#80511d", "#543610", "#704512", "#f5ead8"],
      },
      tokens: { "--surface": "#0f0e12", "--ui-accent": "#e9c68e" },
      lightTokens: { "--surface": "#f9f9f8", "--ui-accent": "#704512" },
      type: { display: '"Helvetica Neue", "Mona Sans", Arial, sans-serif', weight: 400 },
      css: `
        html, body { background: var(--surface); }
        .stage :is(h1, h2) { font-weight: 300; letter-spacing: -.025em; }
        .stage .ch { font-variation-settings: "wght" 300, "wdth" 100; }
        .bh-head h2 { font-size: 118px; line-height: 1.06; }
        body .stage .l-grad .ch { background-image: linear-gradient(#f6f4ef, #f6f4ef); }
        body.light .stage .l-grad .ch { background-image: linear-gradient(#242220, #242220); }
        .stage .kicker, .stage figcaption { font-family: var(--sans); font-weight: 400; letter-spacing: .18em; }
        body.light .bh-row li, body:not(.light) .bh-row li { background: transparent; border: 1px solid var(--bh); border-radius: 0; }
      `,
      sound: { music: false, ui: 0 },
    },
  };
  const deepFreeze = o => {
    for (const v of Object.values(o)) if (v && typeof v === "object") deepFreeze(v);
    return Object.freeze(o);
  };
  const BUILTIN_SKINS = deepFreeze({
    github: { ...GITHUB_SKIN, slideTemplates: { mona: githubMona, floatingMona: githubFloatingMona } },
    academic: ACADEMIC_SKIN,
    dracula: { ...DRACULA_SKIN, slideTemplates: { codeTour: draculaCodeTour, device: draculaDevice, frame: draculaFrame } },
    science: SCIENCE_SKIN,
    business: BUSINESS_SKIN,
    ...PRESENTATION_SKINS,
  });
  const PATTERNS = ["grid", "dots", "cross", "lines", "none"];
  const SKIN_KEY = storeKey("aw-skin");
  // A skin is a data-only overlay on the band themes (see resolveTheme in create); a deck lists them in config.skins.
  const skinParam = () => {
    const pairs = location.hash
      .slice(1)
      .split("&")
      .filter(p => p.includes("="))
      .join("&");
    return new URLSearchParams(pairs).get("skin") ?? new URLSearchParams(location.search).get("skin");
  };
  // Typography (config.type, skin.type): families become CSS variables, so slide CSS writes var(--sans),
  // var(--display) (headings, letter titles) and var(--mono); faces become @font-face rules; the rest styles body.
  const TYPE_VARS = { sans: "--sans", display: "--display", mono: "--mono", width: "--wdth" };
  const TYPE_BODY = { weight: "font-weight", tracking: "letter-spacing", features: "font-feature-settings", adjust: "font-size-adjust" };
  // Values are deck data, not viewer input; still keep them from closing the rule or the style element.
  const cssVal = v => String(v).replace(/[{};<>]/g, "");
  const typeCss = t => {
    const faces = (t.faces || []).map(f => {
      const src = /\b(url|local)\(/.test(f.src) ? cssVal(f.src) : `url(${JSON.stringify(String(f.src))})`;
      const opt = [
        ["font-weight", f.weight],
        ["font-stretch", f.stretch],
        ["font-style", f.style],
        ["unicode-range", f.range],
      ]
        .filter(([, v]) => v != null)
        .map(([k, v]) => ` ${k}: ${cssVal(v)};`);
      return `@font-face { font-family: ${JSON.stringify(String(f.family))}; src: ${src};${opt.join("")} font-display: ${cssVal(f.display || "swap")}; }`;
    });
    const vars = Object.entries(TYPE_VARS)
      .filter(([k]) => t[k] != null)
      .map(([k, v]) => `${v}: ${cssVal(t[k])};`);
    const body = Object.entries(TYPE_BODY)
      .filter(([k]) => t[k] != null)
      .map(([k, v]) => `${v}: ${cssVal(t[k])};`);
    return {
      faces: faces.join("\n"),
      rules: [vars.length ? `:root { ${vars.join(" ")} }` : "", body.length ? `body { ${body.join(" ")} }` : ""].filter(Boolean).join("\n"),
    };
  };
  // Resolved font family lists for canvas text (ctx.font cannot read CSS variables); cleared on a skin change.
  let FONTS = null;
  const font = (role = "sans") => {
    if (!FONTS) {
      const cs = getComputedStyle(document.documentElement);
      FONTS = Object.fromEntries(["sans", "display", "mono"].map(r => [r, cs.getPropertyValue(`--${r}`).trim()]));
    }
    return FONTS[role] || FONTS.sans || "sans-serif";
  };
  /** @type {CracktroDeck.Sound} */
  const SILENT = { cut() {}, techno() {}, slide() {}, touch() {}, step() {}, toggle: () => true, muted: true };
  // The running deck's sound, so simulator controls (knobs.js) can play their mechanical feedback through it.
  let activeSound = SILENT;
  const uiSound = (kind, opts) => {
    if (typeof activeSound.ui === "function") activeSound.ui(kind, opts);
  };
  /**
   * Own one trusted same-origin frame for a slide visit. Entry is idempotent because peers and the lobby can replay it
   * without a matching leave; an actual leave disposes the child while it is still connected.
   * @param {HTMLElement} host
   * @param {CracktroDeck.InteractiveFrameOptions} options
   * @returns {CracktroDeck.InteractiveFrame}
   */
  const interactiveFrame = (host, options) => {
    if (!(host instanceof HTMLElement)) throw new Error("CracktroDeck.interactiveFrame: host must be an HTMLElement");
    if (!options || typeof options.src !== "string" || !options.src.trim() || typeof options.title !== "string" || !options.title.trim()) {
      throw new Error("CracktroDeck.interactiveFrame: src and title are required");
    }
    if (options.label !== undefined && typeof options.label !== "string") throw new Error("CracktroDeck.interactiveFrame: label must be a string");
    const src = new URL(options.src, location.href);
    if (!["http:", "https:"].includes(src.protocol) || src.origin !== location.origin || src.username || src.password) {
      throw new Error("CracktroDeck.interactiveFrame: src must be an HTTP(S) same-origin URL");
    }
    const label = options.label?.trim() || `Activate ${options.title.trim()}`;
    let active = false, disposing = false, generation = 0;
    /** @type {HTMLIFrameElement | null} */
    let frame = null;
    /** @type {HTMLButtonElement | null} */
    let activateButton = null;
    /** @type {Document | null} */
    let childDocument = null;
    /** @type {((event: Event) => void) | null} */
    let onFrameLoad = null;
    /** @type {((event: KeyboardEvent) => void) | null} */
    let onChildKey = null;
    let activated = false, stageVisible = !document.body.classList.contains("cracktro-reading");
    /** @param {HTMLIFrameElement} target */
    const childWindow = target => {
      const child = target.contentWindow;
      if (!child) return null;
      try {
        if (child.location.origin !== location.origin) {
          console.error("CracktroDeck.interactiveFrame: the frame navigated cross-origin; same-origin content is required");
          return null;
        }
      } catch (error) {
        console.error("CracktroDeck.interactiveFrame: could not access the same-origin frame", error);
        return null;
      }
      return child;
    };
    /** @param {boolean} visible */
    const sendVisibility = visible => {
      if (!frame) return;
      const child = childWindow(frame);
      if (child) child.dispatchEvent(new CustomEvent("cracktro:stage-visibility", { detail: { source: "cracktro", visible } }));
    };
    /** @param {HTMLIFrameElement} target @param {number} token */
    const focusFrame = (target, token) => {
      if (!active || generation !== token || frame !== target || !activated || !stageVisible) return;
      target.inert = false;
      target.tabIndex = 0;
      target.focus({ preventScroll: true });
    };
    /** @param {CustomEvent<CracktroDeck.StageVisibility>} event */
    const onStageVisibility = event => {
      stageVisible = event.detail.visible;
      if (!frame) return;
      if (stageVisible) sendVisibility(true);
      else {
        const hadFocus = document.activeElement === frame;
        activated = false;
        frame.inert = true;
        frame.tabIndex = -1;
        if (hadFocus) frame.blur();
        sendVisibility(false);
      }
    };
    return Object.freeze({
      /** @param {CracktroDeck.InteractiveFrameCommand} command */
      send(command) {
        if (command !== "next-step" && command !== "previous-step") {
          throw new Error(`CracktroDeck.interactiveFrame: unknown command "${command}"`);
        }
        if (!frame || !stageVisible || !childDocument || frame.contentDocument !== childDocument) return false;
        const child = childDocument.defaultView;
        return !!child && !child.dispatchEvent(new CustomEvent("cracktro:frame-command", {
          detail: { source: "cracktro", command }, cancelable: true,
        }));
      },
      enter() {
        if (active || disposing) return;
        active = true;
        stageVisible = !document.body.classList.contains("cracktro-reading");
        const token = ++generation;
        let requested = false;
        const button = document.createElement("button");
        button.type = "button";
        button.className = "cr-interactive-frame-activate";
        button.textContent = label;
        const iframe = document.createElement("iframe");
        iframe.className = "cr-interactive-frame-window";
        iframe.title = options.title.trim();
        iframe.loading = "eager";
        iframe.tabIndex = -1;
        iframe.inert = true;
        iframe.style.width = "100%";
        iframe.style.height = "100%";
        iframe.style.border = "0";
        frame = iframe;
        activateButton = button;
        button.addEventListener("click", () => {
          if (!active || frame !== iframe || !stageVisible) return;
          activated = true;
          if (!requested) {
            requested = true;
            iframe.src = src.href;
          }
          focusFrame(iframe, token);
        });
        /** @param {KeyboardEvent} event */
        const handleChildKey = event => {
          if (event.key !== "Escape" || !event.shiftKey || !active || frame !== iframe) return;
          event.preventDefault();
          event.stopPropagation();
          activated = false;
          iframe.inert = true;
          iframe.tabIndex = -1;
          button.focus({ preventScroll: true });
        };
        onChildKey = handleChildKey;
        onFrameLoad = () => {
          if (!active || generation !== token || frame !== iframe || !requested) return;
          const child = childWindow(iframe);
          if (!child) {
            iframe.inert = true;
            iframe.tabIndex = -1;
            activated = false;
            return;
          }
          childDocument?.removeEventListener("keydown", onChildKey, true);
          childDocument = child.document;
          childDocument.addEventListener("keydown", handleChildKey, true);
          sendVisibility(stageVisible);
          focusFrame(iframe, token);
        };
        iframe.addEventListener("load", onFrameLoad);
        window.addEventListener("cracktro:stage-visibility", onStageVisibility);
        host.append(button, iframe);
      },
      leave() {
        if (!active && !frame) return;
        active = false;
        disposing = true;
        generation++;
        window.removeEventListener("cracktro:stage-visibility", onStageVisibility);
        const oldFrame = frame, oldButton = activateButton;
        if (oldFrame && onFrameLoad) oldFrame.removeEventListener("load", onFrameLoad);
        childDocument?.removeEventListener("keydown", onChildKey, true);
        const child = oldFrame ? childWindow(oldFrame) : null;
        const dispose = child?.cracktroDispose;
        frame = null;
        activateButton = null;
        childDocument = null;
        onFrameLoad = null;
        onChildKey = null;
        activated = false;
        try {
          if (typeof dispose === "function") dispose.call(child, "leave");
        } catch (error) {
          console.error("CracktroDeck.interactiveFrame: child disposer failed", error);
        } finally {
          oldFrame?.remove();
          oldButton?.remove();
          disposing = false;
        }
      },
    });
  };
  // Embed links (?slide=<id>&embed=1, or #<id>&embed=1) show one slide inside an iframe (see ---------- embed ----------).
  // Read once at load, before the deck script runs, so a deck can keep its sound silent (CracktroDeck.embed).
  const loadParam = name => {
    const pairs = location.hash
      .slice(1)
      .split("&")
      .filter(p => p.includes("="))
      .join("&");
    return new URLSearchParams(pairs).get(name) ?? new URLSearchParams(location.search).get(name);
  };
  const loadFlag = name => {
    const v = loadParam(name);
    return v != null && !/^(0|off|false|no)$/i.test(v);
  };
  const EMBED = loadFlag("embed");
  // The private presenter window (#<id>&presenter=<sid>, opened from the kiosk dock; see ---------- presenter ----------):
  // read once at load like EMBED, so a deck can keep its own sound silent there (CracktroDeck.presenter). <sid> is the
  // pairing id of the audience window that opened it.
  const PRESENTER = !EMBED && loadFlag("presenter");
  const PRESENTER_SID = PRESENTER ? String(loadParam("presenter")) : "";
  const LIVE_TOKEN = (() => {
    const parts = location.hash.slice(1).split("&");
    const capability = parts.find(part => part.startsWith("live="));
    if (!capability) return null;
    const rest = parts.filter(part => !part.startsWith("live=")).join("&");
    history.replaceState(history.state, "", location.pathname + location.search + (rest ? `#${rest}` : ""));
    const token = capability.slice("live=".length);
    return /^[A-Za-z0-9_-]{43}$/.test(token) ? token : null;
  })();

  // ---------- agentic workflows ----------
  // CracktroDeck.aw: the kit every cracktro deck gets for drawing GitHub Agentic Workflows. It covers agentic engines
  // (brands, marks, a seeded picker), Octicons, and SVG DOM builders for flow nodes: engine agents, people
  // (developer, maintainer, community), output boxes, pills, chips and wire markers. Labels are plain text.
  // The base fm-* classes they emit are styled in runtimeCss; a deck's own CSS overrides them.
  // Engines in AW_ENGINES order; the order seeds pickEngine, so append new engines at the end.
  /** @type {CracktroDeck.Engine[]} */
  const AW_ENGINES = ["codex", "claude", "copilot", "pi", "agy"];
  const AW_NAMES = { copilot: "Copilot", claude: "Claude", codex: "Codex", pi: "Pi", agy: "Antigravity" };
  // Brand colours: disc (bg), mark on the disc (fg), optional disc ring, bare mark on the dark canvas (mark).
  // OpenAI (Codex) and Pi brands are monochrome.
  const AW_BRAND = {
    copilot: { bg: "#8957e5", fg: "#f0f6fc" },
    claude: { bg: "#d97757", fg: "#ffffff", mark: "#d97757" },
    codex: { bg: "#f0f6fc", fg: "#0d0d0d", mark: "#f0f6fc" },
    pi: { bg: "#111111", fg: "#f6f6f6", ring: "#f6f6f6", mark: "#f6f6f6" },
    agy: { bg: "#3186ff", fg: "#ffffff", mark: "#3186ff" },
  };
  // People are only the GitHub mascots: mona (maintainer) and ducky (community contributor); a developer is either.
  const AW_AVATARS = { mona: "assets/avatars/mona.jpg", ducky: "assets/avatars/ducky.jpg" };
  const AW_ROLES = {
    developer: { label: "Developer", avatar: "mona", pill: "b", ring: "#4493f8" },
    maintainer: { label: "Maintainer", avatar: "mona", pill: "b", ring: "#4493f8" },
    community: { label: "Community", avatar: "ducky", pill: "g", ring: "#3fb950" },
  };
  // Primer Octicons (© GitHub, Inc., MIT license) as path lists on a 24 grid, except those listed in AW_GRID.
  const AW_ICONS = {
    copilot: [
      "M23.922 16.992c-.861 1.495-5.859 5.023-11.922 5.023-6.063 0-11.061-3.528-11.922-5.023A.641.641 0 0 1 0 16.736v-2.869a.841.841 0 0 1 .053-.22c.372-.935 1.347-2.292 2.605-2.656.167-.429.414-1.055.644-1.517a10.195 10.195 0 0 1-.052-1.086c0-1.331.282-2.499 1.132-3.368.397-.406.89-.717 1.474-.952 1.399-1.136 3.392-2.093 6.122-2.093 2.731 0 4.767.957 6.166 2.093.584.235 1.077.546 1.474.952.85.869 1.132 2.037 1.132 3.368 0 .368-.014.733-.052 1.086.23.462.477 1.088.644 1.517 1.258.364 2.233 1.721 2.605 2.656a.832.832 0 0 1 .053.22v2.869a.641.641 0 0 1-.078.256ZM12.172 11h-.344a4.323 4.323 0 0 1-.355.508C10.703 12.455 9.555 13 7.965 13c-1.725 0-2.989-.359-3.782-1.259a2.005 2.005 0 0 1-.085-.104L4 11.741v6.585c1.435.779 4.514 2.179 8 2.179 3.486 0 6.565-1.4 8-2.179v-6.585l-.098-.104s-.033.045-.085.104c-.793.9-2.057 1.259-3.782 1.259-1.59 0-2.738-.545-3.508-1.492a4.323 4.323 0 0 1-.355-.508h-.016.016Zm.641-2.935c.136 1.057.403 1.913.878 2.497.442.544 1.134.938 2.344.938 1.573 0 2.292-.337 2.657-.751.384-.435.558-1.15.558-2.361 0-1.14-.243-1.847-.705-2.319-.477-.488-1.319-.862-2.824-1.025-1.487-.161-2.192.138-2.533.529-.269.307-.437.808-.438 1.578v.021c0 .265.021.562.063.893Zm-1.626 0c.042-.331.063-.628.063-.894v-.02c-.001-.77-.169-1.271-.438-1.578-.341-.391-1.046-.69-2.533-.529-1.505.163-2.347.537-2.824 1.025-.462.472-.705 1.179-.705 2.319 0 1.211.175 1.926.558 2.361.365.414 1.084.751 2.657.751 1.21 0 1.902-.394 2.344-.938.475-.584.742-1.44.878-2.497Z",
      "M14.5 14.25a1 1 0 0 1 1 1v2a1 1 0 0 1-2 0v-2a1 1 0 0 1 1-1Zm-5 0a1 1 0 0 1 1 1v2a1 1 0 0 1-2 0v-2a1 1 0 0 1 1-1Z",
    ],
    // Engine marks for workflow nodes (pickEngine): Claude, OpenAI/Codex from Simple Icons (CC0), Pi from pi.dev,
    // Antigravity (agy) from antigravity.google, normalised to a 24 grid. Trademarks belong to their respective owners.
    claude: [
      "m4.7144 15.9555 4.7174-2.6471.079-.2307-.079-.1275h-.2307l-.7893-.0486-2.6956-.0729-2.3375-.0971-2.2646-.1214-.5707-.1215-.5343-.7042.0546-.3522.4797-.3218.686.0608 1.5179.1032 2.2767.1578 1.6514.0972 2.4468.255h.3886l.0546-.1579-.1336-.0971-.1032-.0972L6.973 9.8356l-2.55-1.6879-1.3356-.9714-.7225-.4918-.3643-.4614-.1578-1.0078.6557-.7225.8803.0607.2246.0607.8925.686 1.9064 1.4754 2.4893 1.8336.3643.3035.1457-.1032.0182-.0728-.164-.2733-1.3539-2.4467-1.445-2.4893-.6435-1.032-.17-.6194c-.0607-.255-.1032-.4674-.1032-.7285L6.287.1335 6.6997 0l.9957.1336.419.3642.6192 1.4147 1.0018 2.2282 1.5543 3.0296.4553.8985.2429.8318.091.255h.1579v-.1457l.1275-1.706.2368-2.0947.2307-2.6957.0789-.7589.3764-.9107.7468-.4918.5828.2793.4797.686-.0668.4433-.2853 1.8517-.5586 2.9021-.3643 1.9429h.2125l.2429-.2429.9835-1.3053 1.6514-2.0643.7286-.8196.85-.9046.5464-.4311h1.0321l.759 1.1293-.34 1.1657-1.0625 1.3478-.8804 1.1414-1.2628 1.7-.7893 1.36.0729.1093.1882-.0183 2.8535-.607 1.5421-.2794 1.8396-.3157.8318.3886.091.3946-.3278.8075-1.967.4857-2.3072.4614-3.4364.8136-.0425.0304.0486.0607 1.5482.1457.6618.0364h1.621l3.0175.2247.7892.522.4736.6376-.079.4857-1.2142.6193-1.6393-.3886-3.825-.9107-1.3113-.3279h-.1822v.1093l1.0929 1.0686 2.0035 1.8092 2.5075 2.3314.1275.5768-.3218.4554-.34-.0486-2.2039-1.6575-.85-.7468-1.9246-1.621h-.1275v.17l.4432.6496 2.3436 3.5214.1214 1.0807-.17.3521-.6071.2125-.6679-.1214-1.3721-1.9246L14.38 17.959l-1.1414-1.9428-.1397.079-.674 7.2552-.3156.3703-.7286.2793-.6071-.4614-.3218-.7468.3218-1.4753.3886-1.9246.3157-1.53.2853-1.9004.17-.6314-.0121-.0425-.1397.0182-1.4328 1.9672-2.1796 2.9446-1.7243 1.8456-.4128.164-.7164-.3704.0667-.6618.4008-.5889 2.386-3.0357 1.4389-1.882.929-1.0868-.0062-.1579h-.0546l-6.3385 4.1164-1.1293.1457-.4857-.4554.0608-.7467.2307-.2429 1.9064-1.3114Z",
    ],
    codex: [
      "M22.2819 9.8211a5.9847 5.9847 0 0 0-.5157-4.9108 6.0462 6.0462 0 0 0-6.5098-2.9A6.0651 6.0651 0 0 0 4.9807 4.1818a5.9847 5.9847 0 0 0-3.9977 2.9 6.0462 6.0462 0 0 0 .7427 7.0966 5.98 5.98 0 0 0 .511 4.9107 6.051 6.051 0 0 0 6.5146 2.9001A5.9847 5.9847 0 0 0 13.2599 24a6.0557 6.0557 0 0 0 5.7718-4.2058 5.9894 5.9894 0 0 0 3.9977-2.9001 6.0557 6.0557 0 0 0-.7475-7.0729zm-9.022 12.6081a4.4755 4.4755 0 0 1-2.8764-1.0408l.1419-.0804 4.7783-2.7582a.7948.7948 0 0 0 .3927-.6813v-6.7369l2.02 1.1686a.071.071 0 0 1 .038.052v5.5826a4.504 4.504 0 0 1-4.4945 4.4944zm-9.6607-4.1254a4.4708 4.4708 0 0 1-.5346-3.0137l.142.0852 4.783 2.7582a.7712.7712 0 0 0 .7806 0l5.8428-3.3685v2.3324a.0804.0804 0 0 1-.0332.0615L9.74 19.9502a4.4992 4.4992 0 0 1-6.1408-1.6464zM2.3408 7.8956a4.485 4.485 0 0 1 2.3655-1.9728V11.6a.7664.7664 0 0 0 .3879.6765l5.8144 3.3543-2.0201 1.1685a.0757.0757 0 0 1-.071 0l-4.8303-2.7865A4.504 4.504 0 0 1 2.3408 7.872zm16.5963 3.8558L13.1038 8.364 15.1192 7.2a.0757.0757 0 0 1 .071 0l4.8303 2.7913a4.4944 4.4944 0 0 1-.6765 8.1042v-5.6772a.79.79 0 0 0-.407-.667zm2.0107-3.0231l-.142-.0852-4.7735-2.7818a.7759.7759 0 0 0-.7854 0L9.409 9.2297V6.8974a.0662.0662 0 0 1 .0284-.0615l4.8303-2.7866a4.4992 4.4992 0 0 1 6.6802 4.66zM8.3065 12.863l-2.02-1.1638a.0804.0804 0 0 1-.038-.0567V6.0742a4.4992 4.4992 0 0 1 7.3757-3.4537l-.142.0805L8.704 5.459a.7948.7948 0 0 0-.3927.6813zm1.0976-2.3654l2.602-1.4998 2.6069 1.4998v2.9994l-2.5974 1.4997-2.6067-1.4997Z",
    ],
    pi: ["M17 12H12V7H2V2H17V12Z", "M22 22H17V12H22V22Z", "M7 22H2V7H7V12H12V17H7V22Z"],
    agy: [
      "M21.191 22.28C22.463 23.235 24.373 22.599 22.623 20.849C17.373 15.758 18.486 1.758 11.963 1.758C5.441 1.758 6.554 15.758 1.304 20.849C-0.605 22.758 1.463 23.235 2.736 22.28C7.668 18.94 7.35 13.053 11.963 13.053C16.577 13.053 16.259 18.94 21.191 22.28Z",
    ],
    tag: [
      "M7.75 6.5a1.25 1.25 0 1 0 0 2.5 1.25 1.25 0 0 0 0-2.5Z",
      "M2.5 1h8.44a1.5 1.5 0 0 1 1.06.44l10.25 10.25a1.5 1.5 0 0 1 0 2.12l-8.44 8.44a1.5 1.5 0 0 1-2.12 0L1.44 12A1.497 1.497 0 0 1 1 10.94V2.5A1.5 1.5 0 0 1 2.5 1Zm0 1.5v8.44l10.25 10.25 8.44-8.44L10.94 2.5Z",
    ],
    comment: [
      "M1.5 4.25c0-.966.784-1.75 1.75-1.75h17.5c.966 0 1.75.784 1.75 1.75v12.5a1.75 1.75 0 0 1-1.75 1.75h-9.69l-3.573 3.573A1.458 1.458 0 0 1 5 21.043V18.5H3.25a1.75 1.75 0 0 1-1.75-1.75ZM3.25 4a.25.25 0 0 0-.25.25v12.5c0 .138.112.25.25.25h2.5a.75.75 0 0 1 .75.75v3.19l3.72-3.72a.749.749 0 0 1 .53-.22h10a.25.25 0 0 0 .25-.25V4.25a.25.25 0 0 0-.25-.25Z",
    ],
    pr: [
      "M16 19.25a3.25 3.25 0 1 1 6.5 0 3.25 3.25 0 0 1-6.5 0Zm-14.5 0a3.25 3.25 0 1 1 6.5 0 3.25 3.25 0 0 1-6.5 0Zm0-14.5a3.25 3.25 0 1 1 6.5 0 3.25 3.25 0 0 1-6.5 0ZM4.75 3a1.75 1.75 0 1 0 .001 3.501A1.75 1.75 0 0 0 4.75 3Zm0 14.5a1.75 1.75 0 1 0 .001 3.501A1.75 1.75 0 0 0 4.75 17.5Zm14.5 0a1.75 1.75 0 1 0 .001 3.501 1.75 1.75 0 0 0-.001-3.501Z",
      "M13.405 1.72a.75.75 0 0 1 0 1.06L12.185 4h4.065A3.75 3.75 0 0 1 20 7.75v8.75a.75.75 0 0 1-1.5 0V7.75a2.25 2.25 0 0 0-2.25-2.25h-4.064l1.22 1.22a.75.75 0 0 1-1.061 1.06l-2.5-2.5a.75.75 0 0 1 0-1.06l2.5-2.5a.75.75 0 0 1 1.06 0ZM4.75 7.25A.75.75 0 0 1 5.5 8v8A.75.75 0 0 1 4 16V8a.75.75 0 0 1 .75-.75Z",
    ],
    issue: ["M12 1c6.075 0 11 4.925 11 11s-4.925 11-11 11S1 18.075 1 12 5.925 1 12 1ZM2.5 12a9.5 9.5 0 0 0 9.5 9.5 9.5 9.5 0 0 0 9.5-9.5A9.5 9.5 0 0 0 12 2.5 9.5 9.5 0 0 0 2.5 12Zm9.5 2a2 2 0 1 1-.001-3.999A2 2 0 0 1 12 14Z"],
    repo: [
      "M3 2.75A2.75 2.75 0 0 1 5.75 0h14.5a.75.75 0 0 1 .75.75v20.5a.75.75 0 0 1-.75.75h-6a.75.75 0 0 1 0-1.5h5.25v-4H6A1.5 1.5 0 0 0 4.5 18v.75c0 .716.43 1.334 1.05 1.605a.75.75 0 0 1-.6 1.374A3.251 3.251 0 0 1 3 18.75ZM19.5 1.5H5.75c-.69 0-1.25.56-1.25 1.25v12.651A2.989 2.989 0 0 1 6 15h13.5Z",
      "M7 18.25a.25.25 0 0 1 .25-.25h5a.25.25 0 0 1 .25.25v5.01a.25.25 0 0 1-.397.201l-2.206-1.604a.25.25 0 0 0-.294 0L7.397 23.46a.25.25 0 0 1-.397-.2v-5.01Z",
    ],
    discussion: [
      "M1.75 1h12.5c.966 0 1.75.784 1.75 1.75v9.5A1.75 1.75 0 0 1 14.25 14H8.061l-2.574 2.573A1.458 1.458 0 0 1 3 15.543V14H1.75A1.75 1.75 0 0 1 0 12.25v-9.5C0 1.784.784 1 1.75 1ZM1.5 2.75v9.5c0 .138.112.25.25.25h2a.75.75 0 0 1 .75.75v2.19l2.72-2.72a.749.749 0 0 1 .53-.22h6.5a.25.25 0 0 0 .25-.25v-9.5a.25.25 0 0 0-.25-.25H1.75a.25.25 0 0 0-.25.25Z",
      "M22.5 8.75a.25.25 0 0 0-.25-.25h-3.5a.75.75 0 0 1 0-1.5h3.5c.966 0 1.75.784 1.75 1.75v9.5A1.75 1.75 0 0 1 22.25 20H21v1.543a1.457 1.457 0 0 1-2.487 1.03L15.939 20H10.75A1.75 1.75 0 0 1 9 18.25v-1.465a.75.75 0 0 1 1.5 0v1.465c0 .138.112.25.25.25h5.5a.75.75 0 0 1 .53.22l2.72 2.72v-2.19a.75.75 0 0 1 .75-.75h2a.25.25 0 0 0 .25-.25v-9.5Z",
    ],
    tasklist: [
      "M3 6a1 1 0 0 1 1-1h5a1 1 0 0 1 1 1v5a1 1 0 0 1-1 1H4a1 1 0 0 1-1-1Zm1.5 4.5h4v-4h-4Zm8.25-5a.75.75 0 0 0 0 1.5h7.5a.75.75 0 0 0 0-1.5h-7.5Zm0 6a.75.75 0 0 0 0 1.5h7.5a.75.75 0 0 0 0-1.5h-7.5Zm0 6a.75.75 0 0 0 0 1.5h7.5a.75.75 0 0 0 0-1.5h-7.5Zm-2.97-2.53a.75.75 0 0 1 0 1.06l-3.5 3.5a.75.75 0 0 1-1.06 0l-2-2a.75.75 0 1 1 1.06-1.06l1.47 1.47 2.97-2.97a.75.75 0 0 1 1.06 0Z",
    ],
    stopwatch: [
      "M10.25 0h3.5a.75.75 0 0 1 0 1.5h-1v1.278a9.954 9.954 0 0 1 5.636 2.276L19.72 3.72a.751.751 0 0 1 1.042.018.751.751 0 0 1 .018 1.042l-1.315 1.316A9.959 9.959 0 0 1 22 12.75c0 5.523-4.477 10-10 10s-10-4.477-10-10a9.959 9.959 0 0 1 2.535-6.654L3.22 4.78a.751.751 0 0 1 .018-1.042.751.751 0 0 1 1.042-.018l1.335 1.334a9.958 9.958 0 0 1 5.635-2.276V1.5h-1a.75.75 0 0 1 0-1.5ZM12 21.25a8.5 8.5 0 1 0-.001-17.001A8.5 8.5 0 0 0 12 21.25Z",
    ],
    merge: [
      "M5.45 5.154A4.25 4.25 0 0 0 9.25 7.5h1.378a2.251 2.251 0 1 1 0 1.5H9.25A5.734 5.734 0 0 1 5 7.123v3.505a2.25 2.25 0 1 1-1.5 0V5.372a2.25 2.25 0 1 1 1.95-.218ZM4.25 13.5a.75.75 0 1 0 0 1.5.75.75 0 0 0 0-1.5Zm8.5-4.5a.75.75 0 1 0 0-1.5.75.75 0 0 0 0 1.5ZM5 3.25a.75.75 0 1 0 0 .005V3.25Z",
    ],
    person: ["M12 2.5a5.5 5.5 0 0 1 3.096 10.047 9.005 9.005 0 0 1 5.9 8.181.75.75 0 1 1-1.499.044 7.5 7.5 0 0 0-14.993 0 .75.75 0 0 1-1.5-.045 9.005 9.005 0 0 1 5.9-8.18A5.5 5.5 0 0 1 12 2.5ZM8 8a4 4 0 1 0 8 0 4 4 0 0 0-8 0Z"],
    calendar: [
      "M6.75 0a.75.75 0 0 1 .75.75V3h9V.75a.75.75 0 0 1 1.5 0V3h2.75c.966 0 1.75.784 1.75 1.75v16a1.75 1.75 0 0 1-1.75 1.75H3.25a1.75 1.75 0 0 1-1.75-1.75v-16C1.5 3.784 2.284 3 3.25 3H6V.75A.75.75 0 0 1 6.75 0ZM21 9.5H3v11.25c0 .138.112.25.25.25h17.5a.25.25 0 0 0 .25-.25Zm-17.75-5a.25.25 0 0 0-.25.25V8h18V4.75a.25.25 0 0 0-.25-.25Z",
    ],
    key: [
      "M16.75 8.5a1.25 1.25 0 1 0 0-2.5 1.25 1.25 0 0 0 0 2.5Z",
      "M15.75 0a8.25 8.25 0 1 1-2.541 16.101l-1.636 1.636a1.744 1.744 0 0 1-1.237.513H9.25a.25.25 0 0 0-.25.25v1.448a.876.876 0 0 1-.256.619l-.214.213a.75.75 0 0 1-.545.22H5.25a.25.25 0 0 0-.25.25v1A1.75 1.75 0 0 1 3.25 24h-1.5A1.75 1.75 0 0 1 0 22.25v-2.836c0-.464.185-.908.513-1.236l7.386-7.388A8.249 8.249 0 0 1 15.75 0ZM9 8.25a6.733 6.733 0 0 0 .463 2.462.75.75 0 0 1-.168.804l-7.722 7.721a.25.25 0 0 0-.073.177v2.836c0 .138.112.25.25.25h1.5a.25.25 0 0 0 .25-.25v-1c0-.966.784-1.75 1.75-1.75H7.5v-1c0-.966.784-1.75 1.75-1.75h1.086a.25.25 0 0 0 .177-.073l1.971-1.972a.75.75 0 0 1 .804-.168A6.75 6.75 0 1 0 9 8.25Z",
    ],
    lock: [
      "M6 9V7.25C6 3.845 8.503 1 12 1s6 2.845 6 6.25V9h.5a2.5 2.5 0 0 1 2.5 2.5v8a2.5 2.5 0 0 1-2.5 2.5h-13A2.5 2.5 0 0 1 3 19.5v-8A2.5 2.5 0 0 1 5.5 9Zm-1.5 2.5v8a1 1 0 0 0 1 1h13a1 1 0 0 0 1-1v-8a1 1 0 0 0-1-1h-13a1 1 0 0 0-1 1Zm3-4.25V9h9V7.25c0-2.67-1.922-4.75-4.5-4.75-2.578 0-4.5 2.08-4.5 4.75Z",
    ],
    repoLocked: [
      "M3 2.75A2.75 2.75 0 0 1 5.75 0h14.5a.75.75 0 0 1 .75.75v8a.75.75 0 0 1-1.5 0V1.5H5.75c-.69 0-1.25.56-1.25 1.25v12.651A2.987 2.987 0 0 1 6 15h5.25a.75.75 0 0 1 0 1.5H6A1.5 1.5 0 0 0 4.5 18v1.25c0 .69.56 1.25 1.25 1.25h5a.75.75 0 0 1 0 1.5h-5A2.75 2.75 0 0 1 3 19.25V2.75Z",
      "M15 14.5a3.5 3.5 0 1 1 7 0V16h.25c.966 0 1.75.784 1.75 1.75v4.5A1.75 1.75 0 0 1 22.25 24h-7.5A1.75 1.75 0 0 1 13 22.25v-4.5c0-.966.784-1.75 1.75-1.75H15Zm3.5-2a2 2 0 0 0-2 2V16h4v-1.5a2 2 0 0 0-2-2Z",
    ],
    github: [
      "M10.226 17.284c-2.965-.36-5.054-2.493-5.054-5.256 0-1.123.404-2.336 1.078-3.144-.292-.741-.247-2.314.09-2.965.898-.112 2.111.36 2.83 1.01.853-.269 1.752-.404 2.853-.404 1.1 0 1.999.135 2.807.382.696-.629 1.932-1.1 2.83-.988.315.606.36 2.179.067 2.942.72.854 1.101 2 1.101 3.167 0 2.763-2.089 4.852-5.098 5.234.763.494 1.28 1.572 1.28 2.807v2.336c0 .674.561 1.056 1.235.786 4.066-1.55 7.255-5.615 7.255-10.646C23.5 6.188 18.334 1 11.978 1 5.62 1 .5 6.188.5 12.545c0 4.986 3.167 9.12 7.435 10.669.606.225 1.19-.18 1.19-.786V20.63a2.9 2.9 0 0 1-1.078.224c-1.483 0-2.359-.808-2.987-2.313-.247-.607-.517-.966-1.034-1.033-.27-.023-.359-.135-.359-.27 0-.27.45-.471.898-.471.652 0 1.213.404 1.797 1.235.45.651.921.943 1.483.943.561 0 .92-.202 1.437-.719.382-.381.674-.718.944-.943",
    ],
    globe: [
      "M12 1c6.075 0 11 4.925 11 11s-4.925 11-11 11S1 18.075 1 12 5.925 1 12 1Zm3.241 10.5v-.001c-.1-2.708-.992-4.904-1.89-6.452a13.919 13.919 0 0 0-1.304-1.88L12 3.11l-.047.059c-.354.425-.828 1.06-1.304 1.88-.898 1.547-1.79 3.743-1.89 6.451Zm-12.728 0h4.745c.1-3.037 1.1-5.49 2.093-7.204.39-.672.78-1.233 1.119-1.673C6.11 3.329 2.746 7 2.513 11.5Zm18.974 0C21.254 7 17.89 3.329 13.53 2.623c.339.44.729 1.001 1.119 1.673.993 1.714 1.993 4.167 2.093 7.204ZM8.787 13c.182 2.478 1.02 4.5 1.862 5.953.382.661.818 1.29 1.304 1.88l.047.057.047-.059c.354-.425.828-1.06 1.304-1.88.842-1.451 1.679-3.471 1.862-5.951Zm-1.504 0H2.552a9.505 9.505 0 0 0 7.918 8.377 15.773 15.773 0 0 1-1.119-1.673C8.413 18.085 7.47 15.807 7.283 13Zm9.434 0c-.186 2.807-1.13 5.085-2.068 6.704-.39.672-.78 1.233-1.118 1.673A9.506 9.506 0 0 0 21.447 13Z",
    ],
    package: [
      "M12.876.64V.639l8.25 4.763c.541.313.875.89.875 1.515v9.525a1.75 1.75 0 0 1-.875 1.516l-8.25 4.762a1.748 1.748 0 0 1-1.75 0l-8.25-4.763a1.75 1.75 0 0 1-.875-1.515V6.917c0-.625.334-1.202.875-1.515L11.126.64a1.748 1.748 0 0 1 1.75 0Zm-1 1.298L4.251 6.34l7.75 4.474 7.75-4.474-7.625-4.402a.248.248 0 0 0-.25 0Zm.875 19.123 7.625-4.402a.25.25 0 0 0 .125-.216V7.639l-7.75 4.474ZM3.501 7.64v8.803c0 .09.048.172.125.216l7.625 4.402v-8.947Z",
    ],
    xCircle: [
      "M9.036 7.976a.75.75 0 0 0-1.06 1.06L10.939 12l-2.963 2.963a.75.75 0 1 0 1.06 1.06L12 13.06l2.963 2.964a.75.75 0 0 0 1.061-1.06L13.061 12l2.963-2.964a.75.75 0 1 0-1.06-1.06L12 10.939 9.036 7.976Z",
      "M12 1c6.075 0 11 4.925 11 11s-4.925 11-11 11S1 18.075 1 12 5.925 1 12 1ZM2.5 12a9.5 9.5 0 0 0 9.5 9.5 9.5 9.5 0 0 0 9.5-9.5A9.5 9.5 0 0 0 12 2.5 9.5 9.5 0 0 0 2.5 12Z",
    ],
    shieldCheck: [
      "M16.53 9.78a.75.75 0 0 0-1.06-1.06L11 13.19l-1.97-1.97a.75.75 0 0 0-1.06 1.06l2.5 2.5a.75.75 0 0 0 1.06 0l5-5Z",
      "m12.54.637 8.25 2.675A1.75 1.75 0 0 1 22 4.976V10c0 6.19-3.771 10.704-9.401 12.83a1.704 1.704 0 0 1-1.198 0C5.77 20.705 2 16.19 2 10V4.976c0-.758.489-1.43 1.21-1.664L11.46.637a1.748 1.748 0 0 1 1.08 0Zm-.617 1.426-8.25 2.676a.249.249 0 0 0-.173.237V10c0 5.46 3.28 9.483 8.43 11.426a.199.199 0 0 0 .14 0C17.22 19.483 20.5 15.461 20.5 10V4.976a.25.25 0 0 0-.173-.237l-8.25-2.676a.253.253 0 0 0-.154 0Z",
    ],
    file: [
      "M3 3a2 2 0 0 1 2-2h9.982a2 2 0 0 1 1.414.586l4.018 4.018A2 2 0 0 1 21 7.018V21a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2Zm2-.5a.5.5 0 0 0-.5.5v18a.5.5 0 0 0 .5.5h14a.5.5 0 0 0 .5-.5V8.5h-4a2 2 0 0 1-2-2v-4Zm10 0v4a.5.5 0 0 0 .5.5h4a.5.5 0 0 0-.146-.336l-4.018-4.018A.5.5 0 0 0 15 2.5Z",
    ],
    star: [
      "M12 .25a.75.75 0 0 1 .673.418l3.058 6.197 6.839.994a.75.75 0 0 1 .415 1.279l-4.948 4.823 1.168 6.811a.751.751 0 0 1-1.088.791L12 18.347l-6.117 3.216a.75.75 0 0 1-1.088-.79l1.168-6.812-4.948-4.823a.75.75 0 0 1 .416-1.28l6.838-.993L11.327.668A.75.75 0 0 1 12 .25Z",
    ],
    branch: [
      "M15 4.75a3.25 3.25 0 1 1 6.5 0 3.25 3.25 0 0 1-6.5 0ZM2.5 19.25a3.25 3.25 0 1 1 6.5 0 3.25 3.25 0 0 1-6.5 0Zm0-14.5a3.25 3.25 0 1 1 6.5 0 3.25 3.25 0 0 1-6.5 0ZM5.75 6.5a1.75 1.75 0 1 0-.001-3.501A1.75 1.75 0 0 0 5.75 6.5Zm0 14.5a1.75 1.75 0 1 0-.001-3.501A1.75 1.75 0 0 0 5.75 21Zm12.5-14.5a1.75 1.75 0 1 0-.001-3.501A1.75 1.75 0 0 0 18.25 6.5Z",
      "M5.75 16.75A.75.75 0 0 1 5 16V8a.75.75 0 0 1 1.5 0v8a.75.75 0 0 1-.75.75Z",
      "M17.5 8.75v-1H19v1a3.75 3.75 0 0 1-3.75 3.75h-7a1.75 1.75 0 0 0-1.75 1.75H5A3.25 3.25 0 0 1 8.25 11h7a2.25 2.25 0 0 0 2.25-2.25Z",
    ],
    check: ["M21.03 5.72a.75.75 0 0 1 0 1.06l-11.5 11.5a.747.747 0 0 1-1.072-.012l-5.5-5.75a.75.75 0 1 1 1.084-1.036l4.97 5.195L19.97 5.72a.75.75 0 0 1 1.06 0Z"],
  };
  const AW_GRID = { merge: 16 };
  const awEsc = s => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
  const awBrand = n => AW_BRAND[n] || AW_BRAND.copilot;
  const awDisc = n => `fill="${awBrand(n).bg}"${awBrand(n).ring ? ` stroke="${awBrand(n).ring}" stroke-width="2"` : ""}`;
  const awFg = n => awBrand(n).fg;
  const awMark = n => awBrand(n).mark || "#f0f6fc";
  const awAvatarStyle = n => ({ background: awBrand(n).bg, boxShadow: awBrand(n).ring ? `inset 0 0 0 2px ${awBrand(n).ring}` : "" });
  // Engine policy: the layout's `engines` setting, mirrored into the page as <meta name="cracktro-engines" content="...">.
  // "workflow" (default, also when the tag is missing) draws each workflow with the engine it declares;
  // "random" draws a seeded engine per slide for engine diversity.
  /** @type {CracktroDeck.EnginesMode | ""} */
  let awEnginesMode = "";
  /** @returns {CracktroDeck.EnginesMode} */
  const awEnginesPolicy = () => awEnginesMode || (awEnginesMode = document.querySelector('meta[name="cracktro-engines"]')?.getAttribute("content")?.trim() === "random" ? "random" : "workflow");
  // The engine fixed by the tour the deck was opened on (a config.tours entry's `engine`); create() sets it before
  // building slides. It overrides both modes, so one deck can tell its story once per engine.
  /** @type {CracktroDeck.Engine | ""} */
  let awTourEngine = "";
  // A deterministic engine sequence (mulberry32 over the engine list): the same seed draws the same engines on every
  // load. Each call takes the workflow's declared engine: `workflow` mode returns it (copilot when omitted), `random`
  // mode ignores it and advances the sequence, so a deck switches policy without changing its slides. A tour's fixed
  // engine wins over both.
  /** @param {number} [seed] @param {readonly string[]} [list] @returns {(engine?: string) => string} */
  const awPickEngine = (seed = 0x6a77, list = AW_ENGINES) => {
    let a = seed | 0;
    return engine => {
      a = (a + 0x6d2b79f5) | 0;
      if (awTourEngine) return awTourEngine;
      if (awEnginesPolicy() === "workflow") return engine || "copilot";
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return list[Math.floor((((t ^ (t >>> 14)) >>> 0) / 4294967296) * list.length)];
    };
  };
  const awGrid = n => AW_GRID[n] || 24;
  const awPaths = n => {
    if (!Object.hasOwn(AW_ICONS, n)) throw new Error(`CracktroDeck.aw: unknown icon "${n}"; known: ${Object.keys(AW_ICONS).join(", ")}`);
    return AW_ICONS[n].map(d => path(d));
  };
  // fill null or "" omits the attribute so the mark inherits its group's fill.
  /** @param {string} n @param {number} x @param {number} y @param {number} sz @param {string | null} [fill] */
  const awIcon = (n, x, y, sz, fill = "#f0f6fc") => svgElement("g", { transform: `translate(${x - sz / 2},${y - sz / 2}) scale(${sz / awGrid(n)})`, ...(fill && { fill }) }, awPaths(n));
  const awIconSvg = (n, fill) => svgElement("svg", { viewBox: `0 0 ${awGrid(n)} ${awGrid(n)}`, ...(fill && { fill }) }, awPaths(n));
  /** @param {{ x: number, y: number, w: number, label: string, cls?: string }} o */
  const awPill = ({ x, y, w, label, cls = "" }) => svgElement("g", { class: `fm-pill${cls ? " " + cls : ""}` },
    svgElement("rect", { x, y: y - 25, width: w, height: 50, rx: 25 }), svgElement("text", { x: x + 18 + w / 2, y: y + 8 }, label));
  // A node with `tooltip` or `evidence` becomes a focusable button that opens the Show evidence panel: a tooltip shows
  // its title and explanation, evidence its bundled excerpt, so each node in a flow can carry the concept or source
  // behind it. The entry stays in AW_TOOLTIP (keyed by data-aw-tooltip), out of the markup, so it survives cloning
  // without attribute escaping. Either way the node gets a halo (.fm-halo, drawn first so it sits behind) that lights
  // on hover and focus.
  /** @type {Map<string, Readonly<{ title: string, text?: string, math?: CracktroDeck.Explain["math"], ev?: CracktroDeck.Evidence }>>} */
  const AW_TOOLTIP = new Map();
  let awTipN = 0;
  /** @param {CracktroDeck.AwTooltip | undefined} tooltip @param {CracktroDeck.Evidence | undefined} ev */
  const awTooltipAttrs = (tooltip, ev) => {
    if (tooltip == null && ev == null) return null;
    if (tooltip != null && ev != null) throw new Error("CracktroDeck.aw: a node takes tooltip or evidence, not both");
    const key = `i${++awTipN}`;
    const attrs = { "data-aw-tooltip": key, tabindex: 0, role: "button", "aria-haspopup": "dialog" };
    if (ev != null) {
      evidenceCheck(ev, "CracktroDeck.aw: evidence");
      AW_TOOLTIP.set(key, Object.freeze({ title: ev.title, ev }));
      return { ...attrs, "aria-label": `Show evidence: ${ev.title}` };
    }
    const { title, text, math: m } = /** @type {any} */ (tooltip);
    explainCheck({ title, text, math: m }, "CracktroDeck.aw: tooltip");
    AW_TOOLTIP.set(key, Object.freeze({ title, text, math: m }));
    return { ...attrs, "aria-label": `About ${title}` };
  };
  // halo: the shape's halo element, emitted only for an interactive node
  /** @param {string} base @param {{ id?: string, cls?: string, tooltip?: CracktroDeck.AwTooltip, evidence?: CracktroDeck.Evidence }} o @param {SVGElement} halo @param {...CracktroDeck.Child} children */
  const awNode = (base, { id, cls, tooltip, evidence: ev }, halo, ...children) => {
    const ia = awTooltipAttrs(tooltip, ev);
    return svgElement("g", { class: `${base}${ia ? " fm-tooltip" : ""}${ia && ev != null ? " fm-evidence" : ""}${cls ? " " + cls : ""}`, ...(id && { id }), ...ia }, ia ? halo : null, ...children);
  };
  // a ring around the disc, or a stadium around the disc and its label pill (x-34 .. x+w)
  const awHaloDisc = (x, y, w) => w ? svgElement("rect", { class: "fm-halo", x: x - 48, y: y - 48, width: w + 62, height: 96, rx: 48 }) : svgElement("circle", { class: "fm-halo", cx: x, cy: y, r: 48 });
  // An engine disc with a centred mark: the engine's own mark (nudged 1 down) or any Octicon (centred, white).
  /** @param {CracktroDeck.AwBadge} o */
  const awBadge = ({ x, y, r = 34, engine = "copilot", icon = engine, size = r + 4, dy = icon === engine ? 1 : 0, fill = icon === engine ? awFg(engine) : "#f0f6fc" }) => {
    const { bg, ring } = awBrand(engine);
    return fragment(svgElement("circle", { cx: x, cy: y, r, fill: bg, ...(ring && { stroke: ring, "stroke-width": 2 }) }), awIcon(icon, x, y + dy, size, fill));
  };
  /** @param {CracktroDeck.AwAgent} o */
  const awAgent = ({ id, x, y, w, label, engine = "copilot", cls, tooltip, evidence: ev }) => awNode("fm-task", { id, cls, tooltip, evidence: ev }, awHaloDisc(x, y, w),
    w ? awPill({ x, y, w, label: label ?? AW_NAMES[engine] ?? engine }) : null, awBadge({ x, y, engine }));
  let awClipN = 0;
  const awAvatarClip = id => svgElement("clipPath", { id, clipPathUnits: "objectBoundingBox" }, svgElement("circle", { cx: ".5", cy: ".5", r: ".5" }));
  /** @param {CracktroDeck.AwPerson} o */
  const awPerson = ({ id, x, y, w = 200, label, role = "developer", avatar, clip, cls, tooltip, evidence: ev }) => {
    const r = AW_ROLES[role];
    if (!r) throw new Error(`CracktroDeck.aw: unknown role "${role}"; known: ${Object.keys(AW_ROLES).join(", ")}`);
    const href = AW_AVATARS[avatar || r.avatar];
    if (!href) throw new Error(`CracktroDeck.aw: unknown avatar "${avatar}"; people are only the mascots ${Object.keys(AW_AVATARS).join(", ")}`);
    const own = clip ? null : awAvatarClip((clip = `awAvatar${++awClipN}`));
    return awNode("fm-task", { id, cls, tooltip, evidence: ev }, awHaloDisc(x, y, w), own,
      w ? awPill({ x, y, w, label: label ?? r.label, cls: r.pill }) : null,
      svgElement("circle", { cx: x, cy: y, r: 34, fill: "#0d1117", stroke: r.ring, "stroke-width": 3 }),
      svgElement("image", { href, x: x - 31, y: y - 31, width: 62, height: 62, "clip-path": `url(#${clip})` }));
  };
  /** @param {CracktroDeck.AwNode & { icon: string, fill?: string }} o */
  const awBox = ({ id, x, y, icon, fill, cls, tooltip, evidence: ev }) =>
    awNode("fm-out", { id, cls, tooltip, evidence: ev }, svgElement("rect", { class: "fm-halo", x: x - 50, y: y - 48, width: 100, height: 96, rx: 26 }),
      svgElement("rect", { x: x - 36, y: y - 34, width: 72, height: 68, rx: 14 }), awIcon(icon, x, y, 34, fill === undefined ? "var(--fm-out-ink)" : fill));
  /** @param {{ cx: number, y: number, w: number, icon: string, label: string }} o */
  const awChip = ({ cx, y, w, icon, label }) => fragment(svgElement("rect", { x: cx - w / 2, y: y - 26, width: w, height: 52, rx: 14 }),
    awIcon(icon, cx - w / 2 + 26, y, 24), svgElement("text", { x: cx - w / 2 + 46, y: y + 7 }, label));
  // Arrowhead <marker> for marker-end="url(#<id>)"; arrows(prefix) gives url(#<prefix>P) purple (agent work) and
  // url(#<prefix>B) blue (people and GitHub) for fm-wire edges.
  /** @param {string} id @param {string} fill @param {number} [size] */
  const awArrow = (id, fill, size = 7) => svgElement("marker", { id, viewBox: "0 0 10 10", refX: 9, refY: 5, markerWidth: size, markerHeight: size, orient: "auto" }, path("M0 0L10 5L0 10z", { fill }));
  const awArrows = prefix => fragment(awArrow(prefix + "P", "#ab7df8"), awArrow(prefix + "B", "#4493f8"));
  /** @param {{ id?: string, d: string, color?: "p" | "b", prefix?: string }} o */
  const awWire = ({ id, d, color = "p", prefix }) => path(d, { class: `fm-wire ${color}`, ...(id && { id }), ...(prefix && { "marker-end": `url(#${prefix}${color === "b" ? "B" : "P"})` }) });
  /** @param {{ cls?: string, viewBox?: string, label?: string }} o @param {...CracktroDeck.Child} children */
  const awSvg = ({ cls = "fm-svg", viewBox, label }, ...children) =>
    svgElement("svg", { class: cls, ...(viewBox && { viewBox }), ...(label && { role: "img", "aria-label": label }) }, ...children);

  // Processes: a swimlane flow whose token (.fm-dot) walks a SEQ of edges, lighting each node (.on) and its lane on arrival.
  // Swimlane header: the band, a title per [x0, x1, title] (id `<id><i>`, .mra-lane lights with .on) and a divider at each inner x0.
  /** @param {readonly CracktroDeck.AwLane[]} rows @param {{ id: string, width: number, height: number }} o */
  const awLanes = (rows, { id, width, height }) => {
    const g = fragment(svgElement("rect", { class: "fm-lane", x: 0, y: 0, width, height: 60 }));
    rows.forEach(([x0, x1, t], i) => {
      g.append(svgElement("text", { class: "fm-lane-t mra-lane", id: `${id}${i}`, x: (x0 + x1) / 2, y: 40 }, t));
      if (x0) g.append(svgElement("line", { class: "fm-div", x1: x0, y1: 0, x2: x0, y2: height }));
    });
    return g;
  };
  // Edges: an .fm-wire per [id, path, class, label, lx, ly, anchor, labelClass], each followed by its .mra-l label (text;
  // a list stacks tspans 26 apart; null omits it), so `.fm-wire.hot + .mra-l` lights it. `prefix` picks url(#<prefix>P) for classes
  // starting with p, else B; `marker(cls, edgeId)` returns any marker id, or "" for none; `id(edgeId)` maps element ids.
  /** @param {readonly CracktroDeck.AwEdge[]} rows @param {CracktroDeck.AwEdgeOptions} [o] */
  const awEdges = (rows, { prefix, marker, id = x => x } = {}) => {
    const mk = marker || (c => (prefix ? prefix + (c.startsWith("p") ? "P" : "B") : ""));
    const g = fragment();
    for (const [eid, d, c, lab, lx, ly, an = "middle", extra] of rows) {
      const m = mk(c, eid);
      g.append(path(d, { class: `fm-wire ${c}`, id: id(eid), ...(m && { "marker-end": `url(#${m})` }) }));
      if (lab != null)
        g.append(svgElement("text", { class: `mra-l ${c}${extra ? " " + extra : ""}`, x: lx, y: ly, "text-anchor": an },
          typeof lab === "string" ? lab : lab.map((l, k) => svgElement("tspan", { x: lx, dy: k ? 26 : 0 }, l))));
    }
    return g;
  };
  // Every slide animation loops at most this many times per visit, then holds its finished frame: infinite CSS and Web
  // Animations in the current slide are capped by the frame loop, and aw.process / aw.race stop after this many cycles.
  // config.animationLoops sets it (a positive integer, or Infinity to never cap); CracktroDeck.animationLoops() reads it.
  const DEFAULT_LOOPS = 8;
  let MAX_LOOPS = DEFAULT_LOOPS;
  const animationLoops = () => MAX_LOOPS;
  const awEase = (/** @type {number} */ u) => (u < 0.5 ? 2 * u * u : 1 - (-2 * u + 2) ** 2 / 2);
  // Start time of each step (ms from cycle start) and when the last one ends; a step lasts s[2] or `step`.
  /** @param {readonly CracktroDeck.AwStep[]} seq @param {number} start @param {number} step */
  const awTimeline = (seq, start, step) => {
    const at = [];
    let end = start;
    for (const s of seq) {
      at.push(end);
      end += s[2] || step;
    }
    return { at, end };
  };
  // The process engine: call reset() in enter and tick(t) in tick. Each cycle (start + steps + hold) clears `clear`
  // classes and lights `first`; a step [edge, node(s), ms?] moves the dot along the edge (eased over `arrive` of the
  // step, coloured by `colour(path)`) and lights the node once it arrives. A null edge, or one named in `stages`, is a
  // stage: the dot hides, nodes up to it light and stages[edge](f, k, cycle) draws it (f 0..1).
  /** @param {CracktroDeck.AwProcessOptions} o @returns {CracktroDeck.AwProcess} */
  const awProcess = o => {
    const { svg: root, seq, start = 900, step = 1000, hold = 1200, first, lane = {}, lanePrefix = "", clear = ["on", "hot"], stages = {}, arrive = 0.8 } = o;
    const $ = (/** @type {string} */ id) => /** @type {SVGElement} */ root.querySelector("#" + id);
    const dot = /** @type {SVGElement} */ o.dot || root.querySelector(".fm-dot");
    const resolve = o.resolve || (id => id);
    const colour = o.colour || (p => (p.classList.contains("b") ? "#4493f8" : "#ab7df8"));
    const pop = o.pop || (() => {});
    const { at, end } = awTimeline(seq, start, step);
    const cycle = end + hold;
    const sel = clear.map(c => "." + c).join(", ");
    let t0 = 0,
      cyc = -1,
      popK = -1,
      held = false;
    /** @param {string | readonly string[]} nids */
    const light = nids => {
      for (const n of [].concat(/** @type {any} */ nids)) {
        const id = resolve(n, cyc);
        $(id).classList.add("on");
        if (id in lane) $(lanePrefix + lane[id]).classList.add("on");
        if (o.onLight) o.onLight(id, cyc);
      }
    };
    const isStage = (/** @type {string | null} */ eid) => eid == null || Object.prototype.hasOwnProperty.call(stages, eid);
    /** @param {number} t */
    const tick = t => {
      if (o.still && reducedMotion()) {
        if (cyc !== -2) ((cyc = -2), o.still());
        t0 = 0;
        return;
      }
      if (!t0) t0 = t;
      // after MAX_LOOPS cycles the flow holds the last frame of the final cycle (every node lit, the dot hidden)
      const last = MAX_LOOPS * cycle - 1;
      if (t - t0 >= last) {
        if (held) return;
        held = true;
      }
      const e = Math.min(t - t0, last),
        c = Math.floor(e / cycle),
        u = e % cycle;
      if (o.onFrame) o.onFrame(e, c);
      if (c !== cyc) {
        cyc = c;
        root.querySelectorAll(sel).forEach(x => x.classList.remove(...clear));
        if (o.onCycle) o.onCycle(c);
        if (first) light(first);
        popK = -1;
      }
      root.querySelectorAll(".fm-wire.hot").forEach(w => w.classList.remove("hot"));
      if (u < start || u >= end) {
        dot.style.opacity = "0";
        if (o.onRest) o.onRest(u >= end, c);
        return;
      }
      let k = 0;
      while (k + 1 < seq.length && at[k + 1] <= u) k++;
      const [eid, nid, dur] = seq[k],
        f = (u - at[k]) / (dur || step);
      if (isStage(eid)) {
        dot.style.opacity = "0";
        for (let j = 0; j <= k; j++) light(seq[j][1]);
        const fn = stages[String(eid)];
        if (fn) fn(f, k, c);
        return;
      }
      const p = /** @type {SVGGeometryElement} */ (/** @type {unknown} */ ($(resolve(/** @type {string} */ (eid), c)))),
        q = p.getPointAtLength(p.getTotalLength() * awEase(Math.min(1, f / arrive)));
      p.classList.add("hot");
      if (dot.style.opacity !== "1") pop(0);
      dot.style.opacity = "1";
      dot.setAttribute("cx", String(q.x));
      dot.setAttribute("cy", String(q.y));
      dot.setAttribute("fill", colour(p));
      for (let j = 0; j < k; j++) light(seq[j][1]);
      if (o.onMove) o.onMove(k, f, f >= arrive, c);
      if (f >= arrive) {
        if (popK !== k) {
          popK = k;
          pop(k);
          if (o.onArrive) o.onArrive(k, nid, c);
        }
        light(nid);
      }
    };
    return {
      at,
      end,
      cycle,
      tick,
      light,
      reset() {
        t0 = 0;
        cyc = -1;
        held = false;
      },
      get cycleIndex() {
        return cyc;
      },
    };
  };
  // A scripted process (cue sheet): build one cycle with at(ms, fn) cues and flight(ms, edgeId, ms, colour, k) dot moves
  // (the edge is .hot and pop(k) sounds while it flies), then call play(u) each frame with the ms into the cycle. clear()
  // forgets the cues and returns the sheet, so a cycle script starts with `const { at, flight } = cues.clear()`.
  /** @param {CracktroDeck.AwCuesOptions} o @returns {CracktroDeck.AwCues} */
  const awCues = o => {
    const root = o.svg,
      dot = /** @type {SVGElement} */ o.dot || root.querySelector(".fm-dot"),
      pop = o.pop || (() => {});
    /** @type {[number, () => void][]} */
    let ev = [],
      evI = 0;
    /** @type {{ p: SVGGeometryElement, start: number, dur: number, col: string } | null} */
    let fly = null;
    /** @type {CracktroDeck.AwCues} */
    const cues = {
      at: (ms, fn) => void ev.push([ms, fn]),
      flight(ms, id, dur, col, k = 0) {
        const p = /** @type {SVGGeometryElement} */ (/** @type {unknown} */ (root.querySelector("#" + id)));
        cues.at(ms, () => {
          fly = { p, start: ms, dur, col };
          p.classList.add("hot");
          pop(k);
        });
        cues.at(ms + dur, () => {
          fly = null;
          p.classList.remove("hot");
        });
      },
      clear() {
        ev = [];
        evI = 0;
        fly = null;
        return cues;
      },
      play(u) {
        while (evI < ev.length && ev[evI][0] <= u) ev[evI++][1]();
        if (!fly) {
          dot.style.opacity = "0";
          return;
        }
        const q = fly.p.getPointAtLength(fly.p.getTotalLength() * awEase(Math.min(1, (u - fly.start) / fly.dur)));
        dot.style.opacity = "1";
        dot.setAttribute("cx", String(q.x));
        dot.setAttribute("cy", String(q.y));
        dot.setAttribute("fill", fly.col);
      },
    };
    return cues;
  };
  // Concept slides: one idea of the talk as a manifesto (a kicker, a neutral problem line, the largest green answer
  // line(s) and one live visual), entering and leaving horizontally on a light, gridless band (conceptTheme). Layout
  // "split" puts the copy left and a 770px visual square right; "center" stacks the copy with the visual between the
  // problem and answer lines. A visual is an element or { el, reset?, tick? }: concept() resets it on enter and ticks it.
  /** @param {Partial<CracktroDeck.Theme>} [o] @returns {CracktroDeck.Theme} */
  const awConceptTheme = (o = {}) => ({
    light: true,
    base: [200, 209, 218],
    pal: ["#000000", "#000000", "#000000", "#000000"],
    grid: [200, 209, 218, 0, 0],
    ang: 0,
    cell: 32,
    accent: ["#56d364", "#2ea043", "#aff5b4", "#4493f8"],
    prog: [0],
    ...o,
  });
  /** @param {CracktroDeck.AwConceptOptions} o @returns {CracktroDeck.Slide} */
  const awConcept = o => {
    const { kicker, problem, answer, layout = "split", visual, mascot, cls, enter, tick, ...rest } = o;
    /** @type {CracktroDeck.AwVisual | null} */
    const vis = !visual ? null : visual instanceof Element ? { el: visual } : visual;
    if (vis) vis.el.classList.add("cn-vis");
    const copy = h(
      "div",
      { class: "cn-copy" },
      h("div", { class: "kicker" }, kicker),
      h("h2", { class: "cn-stop" }, problem),
      layout === "center" && vis ? vis.el : null,
      [answer].flat().map(a => h("h2", { class: "cn-go" }, a))
    );
    let lean = null;
    if (mascot) {
      const m = typeof mascot === "string" ? { href: mascot } : mascot;
      const { width = 411, height = 565, rotate = 14 } = m;
      lean = h("div", { class: "cn-mascot", "aria-hidden": "true" });
      lean.append(svgElement("svg", { viewBox: `0 0 ${width} ${height}` }, svgElement("image", { href: m.href, width, height, transform: `rotate(${rotate} 120 ${height})` })));
    }
    /** @type {CracktroDeck.Slide} */
    const slide = {
      ...rest,
      el: h("section", { class: `slide cn cn-${layout}${cls ? " " + cls : ""}` }, copy, layout === "center" || !vis ? null : vis.el, lean),
      enter(dir) {
        if (vis && vis.reset) vis.reset();
        if (enter) enter.call(slide, dir);
      },
    };
    if (vis?.tick || tick) {
      slide.tick = t => {
        if (vis && vis.tick) vis.tick(t);
        if (tick) tick.call(slide, t);
      };
    }
    return slide;
  };

  /** GitHub Universe title hero, adapted from the Factory Mindset deck.
   * @param {CracktroDeck.GitHubMonaOptions} options @returns {CracktroDeck.Slide} */
  function githubMona({ title, kicker, ...meta }) {
    const width = 1792, height = 472;
    const tileWidth = height * 310 / 451, rowHeight = height * 1.03 / 3, rowWidth = rowHeight * 907 / 454;
    const scale = width / (height * 3.2);
    const shapes = {
      d: "M453.32 453.297H841.977C841.026 433.828 837.558 418.62 824.435 403.865C809.635 387.207 790.619 373.109 781.825 351.963C754.695 286.642 826.293 244.713 867.566 210.307C890.594 191.11 884.587 163.096 884.587 163.096C884.587 163.096 911.083 136.057 905.96 117.291C900.838 98.5242 883.771 108.769 883.771 108.769C883.771 108.769 833.433 151.424 792.908 151.424C792.908 151.424 732.778 0 606.49 0H453.32V453.297Z",
      m: "M906.579 241.403C906.579 209.831 892.005 190.475 873.828 176.695C877.409 173.907 879.517 169.329 878.814 164.298C877.998 158.541 873.284 153.894 867.55 153.146C859.753 152.149 853.09 158.019 852.704 165.567C846.063 163.187 840.261 162.031 836.454 161.646C834.822 161.487 833.439 160.445 832.804 158.903C825.144 140.295 774.805 27.3792 680.565 27.3792C638.227 27.3792 619.845 30.9149 590.562 40.7968C589.407 41.1821 588.092 41.5674 587.027 41.0007L582.584 35.5158C565.518 14.4828 544.802 0 496.503 0H453.281V453.297C453.281 453.297 637.501 453.297 692.962 453.297C885.795 393.553 906.579 282.359 906.579 241.403Z",
    };
    const tiles = [
      ["ddd", "#c05200"], ["mmm", "#583af7"], ["dmd", "#5fed83"], ["mmm", "#bba00a"],
      ["ddd", "#180e27"], ["mmm", "#ae85ff"], ["ddd", "#f73678"], ["mmm", "#c05200"],
      ["dmd", "#583af7"], ["mmm", "#5fed83"], ["ddd", "#bba00a"],
    ].map(([chars, fill]) => svgElement("g", { fill }, [...chars].map((char, row) =>
      svgElement("svg", { x: row * .35 * rowWidth, y: height - (2.98 - .99 * row) * rowHeight,
        width: rowWidth, height: rowHeight, viewBox: "0 0 907 454", overflow: "visible" },
      svgElement("rect", { width: 454, height: 453.297 }), svgElement("path", { d: shapes[char] })))));
    const size = height * 1.8;
    const mona = svgElement("image", {
      href: new URL("assets/github-skin/universe-mona.webp", RUNTIME_SRC || location.href).href,
      x: width * .786 - size / 2, y: (height - size) / 2, width: size, height: size,
    });
    const art = svgElement("svg", { class: "gh-mona-art", viewBox: "0 0 1920 1080", "aria-hidden": "true", focusable: "false" },
      svgElement("svg", { x: 64, y: 528, width, height, overflow: "hidden" },
        svgElement("rect", { class: "gh-mona-band", width, height }), mona,
        svgElement("g", { transform: `scale(${scale} 1)` }, [...tiles].reverse())),
      svgElement("path", { class: "gh-mona-rules",
        d: "M0 72H1920 M0 528H1920 M0 1000H1920 M64 0V1080 M1856 0V1080 M960 0V72 M960 1000V1080" }));
    const duration = 3000;
    const offset = (ms, span) => ms >= span ? 0 : 2 ** (-10 * Math.max(0, ms) / span);
    const draw = ms => {
      const common = offset(ms, duration) * 10;
      tiles.forEach((tile, i) => {
        const stagger = offset(ms, 1500 + 100 * i) * (20 * i + 20);
        tile.setAttribute("transform", `translate(${(38 * i - 139) * tileWidth / 100 - (common + stagger) * width / (100 * scale)} 0)`);
      });
      mona.setAttribute("transform", `translate(${-width * offset(ms - 600, 2250)} 0)`);
    };
    let start = 0, elapsed = duration;
    const still = () => draw(elapsed = duration);
    still();
    return {
      ...meta,
      el: h("section", { class: "slide gh-mona" }, art,
        kicker && h("p", { class: "gh-mona-kicker" }, kicker),
        h("h1", { class: "gh-mona-title" }, title)),
      enter() {
        if (reducedMotion()) return still();
        start = now();
        draw(elapsed = 0);
      },
      tick(t) {
        if (elapsed < duration) draw(elapsed = reducedMotion() ? duration : Math.min(duration, Math.max(0, t - start)));
      },
      remaining: () => duration - elapsed,
      still,
    };
  }

  /** @param {Omit<CracktroDeck.AwConceptOptions, "mascot">} options @returns {CracktroDeck.Slide} */
  function githubFloatingMona({ cls, ...options }) {
    return awConcept({
      layout: "center",
      ...options,
      cls: cls ? `gh-floating-mona ${cls}` : "gh-floating-mona",
      mascot: new URL("assets/github-skin/mona-full.png", RUNTIME_SRC || location.href).href,
    });
  }

  // Dracula skin templates: an editor, terminal or browser window, or a phone or laptop, framing a screenshot or any
  // element; a stepped code tour in an editor window; and a slide around one framed screenshot. Their CSS ships in
  // the runtime with Dracula fallbacks, so they keep their look under other skins.
  const DRACULA_FRAMES = ["editor", "terminal", "browser", "phone", "laptop"];
  /** @param {CracktroDeck.DraculaFrameOptions} [options] @returns {HTMLElement} */
  function draculaFrame(options = {}) {
    const { kind = "browser", title, url, src, alt, content, label } = options;
    if (!DRACULA_FRAMES.includes(kind)) throw new Error(`CracktroDeck.skins.dracula.slideTemplates.frame: kind must be one of ${DRACULA_FRAMES.join(", ")}`);
    if ((src == null) === (content == null)) throw new Error("CracktroDeck.skins.dracula.slideTemplates.frame: pass exactly one of src or content");
    if (src != null && (typeof src !== "string" || !src)) throw new Error("CracktroDeck.skins.dracula.slideTemplates.frame: src must be a non-empty image URL");
    if (src != null && typeof alt !== "string") throw new Error("CracktroDeck.skins.dracula.slideTemplates.frame: alt is required with src (\"\" for a decorative image)");
    if (content != null && !(content instanceof Node)) throw new Error("CracktroDeck.skins.dracula.slideTemplates.frame: content must be a DOM node");
    const dots = h("span", { class: "dr-frame-dots", "aria-hidden": "true" }, h("i"), h("i"), h("i"));
    const bar = kind === "browser" ? h("div", { class: "dr-frame-bar" }, dots, h("span", { class: "dr-frame-url" }, url || title || "localhost"))
      : kind === "editor" || kind === "terminal" ? h("div", { class: "dr-frame-bar" }, dots, title ? h("span", { class: "dr-frame-title" }, title) : null)
      : null;
    const screen = h("div", { class: "dr-frame-screen" }, src != null ? h("img", { src, alt, decoding: "async" }) : content);
    return h("div", { class: `dr-frame dr-frame-${kind}`, ...(label && { role: "group", "aria-label": label }) }, bar, screen);
  }

  /** @param {CracktroDeck.DraculaCodeTourOptions} options @returns {CracktroDeck.Slide} */
  function draculaCodeTour({ title, kicker, file, code, first = 1, stops, ...meta }) {
    const name = "CracktroDeck.skins.dracula.slideTemplates.codeTour";
    if (!title) throw new Error(`${name}: title is required`);
    if (!Array.isArray(stops) || !stops.length) throw new Error(`${name}: stops must be a non-empty array`);
    const pre = ansi(code, { first, label: file ? `${file} source` : "Source code" });
    pre.classList.add("dr-tour-code");
    const lines = /** @type {HTMLElement[]} */ ([...pre.querySelectorAll(".cr-ansi-l")]);
    const last = first + lines.length - 1;
    for (const [i, stop] of stops.entries()) {
      if (typeof stop?.note !== "string" || !stop.note.trim()) throw new Error(`${name}: stops[${i}].note must be a non-empty string`);
      if (!Array.isArray(stop.lines) || stop.lines.some(n => !Number.isInteger(n) || n < first || n > last))
        throw new Error(`${name}: stops[${i}].lines must list line numbers in ${first}-${last}`);
    }
    const span = (/** @type {readonly number[]} */ ls) => {
      if (!ls.length) return "Whole file";
      const lo = Math.min(...ls), hi = Math.max(...ls);
      return lo === hi ? `Line ${lo}` : `Lines ${lo}–${hi}`;
    };
    const count = h("span", { class: "dr-tour-count" }),
      where = h("span", { class: "dr-tour-where" }),
      note = h("p", { class: "dr-tour-note" }),
      pips = stops.map(() => h("i"));
    const tour = reveal(pre, stops.length - 1, {
      describe: step => stops[step]?.note,
      onStep(i, _n, { instant }) {
        const stop = stops[i], on = new Set(stop.lines);
        lines.forEach((line, j) => line.classList.toggle("dr-on", on.has(first + j)));
        pre.classList.toggle("dr-focus", on.size > 0);
        pips.forEach((pip, j) => pip.classList.toggle("on", j <= i));
        count.textContent = `${i + 1} / ${stops.length}`;
        where.textContent = span(stop.lines);
        note.textContent = stop.note;
        const still = instant || reducedMotion();
        const top = on.size ? lines[Math.min(...stop.lines) - first] : null;
        if (top) pre.scrollTo?.({ top: Math.max(0, top.offsetTop - pre.clientHeight / 4), behavior: still ? "instant" : "smooth" });
        if (!still) note.animate?.([{ opacity: 0, transform: "translateY(12px)" }, { opacity: 1, transform: "none" }], { duration: 280, easing: "cubic-bezier(.2,.8,.2,1)" });
      },
    });
    const editor = draculaFrame({ kind: "editor", title: file, content: pre });
    return {
      reading: { summary: title, blocks: [
        { type: "code", text: Array.isArray(code) ? code.join("\n") : String(code) },
        { type: "text", text: stops.map((stop, i) => `${i + 1}. ${span(stop.lines)}: ${stop.note}`).join("\n") },
      ] },
      ...meta,
      el: h("section", { class: "slide dr-tour" }, head(kicker, title),
        h("div", { class: "dr-tour-body" }, editor,
          h("aside", { class: "dr-tour-side" }, h("div", { class: "dr-tour-pips", "aria-hidden": "true" }, pips),
            h("div", { class: "dr-tour-meta" }, count, where), note))),
      enter: tour.enter,
      onNext: tour.onNext,
      onPrev: tour.onPrev,
      steps: tour.steps,
      describe: tour.describe,
      still: tour.still,
    };
  }

  /** @param {CracktroDeck.DraculaDeviceOptions} options @returns {CracktroDeck.Slide} */
  function draculaDevice({ title, kicker, caption, kind = "browser", url, src, alt, content, frameTitle, ...meta }) {
    if (!title) throw new Error("CracktroDeck.skins.dracula.slideTemplates.device: title is required");
    const frame = draculaFrame({ kind, title: frameTitle, url, src, alt, content });
    return {
      reading: { summary: caption || alt || title },
      ...meta,
      el: h("section", { class: `slide dr-device dr-device-${kind}` }, head(kicker, title),
        h("figure", { class: "dr-device-fig" }, frame, caption ? h("figcaption", {}, caption) : null)),
    };
  }

  // Tiles: an n×n board of green swatches and code glyphs (text, or aw.icons names) where `flips` random tiles turn
  // over every `every` ms and land as a glyph with probability `mix`, the factory turning code into features.
  /** @param {CracktroDeck.AwTilesOptions} [o] @returns {CracktroDeck.AwVisual} */
  const awTiles = (o = {}) => {
    const {
      n = 7,
      glyphs = ["=", "(", ")", "<", "{", "}", "/>", "pr", "branch", "check"],
      palette = ["#aff5b4", "#7ee787", "#3fb950", "#3fb950", "#2ea043", "#238636", "#30363d", "#161b22", "#0d1117"],
      mix = 0.2,
      grey = 0.3,
      flips = 2,
      every = 110,
      rand = Math.random,
    } = o;
    const pick = (/** @type {readonly any[]} */ a) => a[(rand() * a.length) | 0];
    /** @type {HTMLElement[]} */
    const tiles = [];
    const paint = (/** @type {HTMLElement} */ c, /** @type {boolean} */ glyph) => {
      if (glyph) {
        const g = pick(glyphs);
        c.className = "cn-tile g" + (rand() < grey ? " grey" : "");
        c.style.background = "";
        c.replaceChildren(AW_ICONS[g] ? awIconSvg(g) : h("b", {}, g));
      } else {
        c.className = "cn-tile";
        c.replaceChildren();
        c.style.background = pick(palette);
      }
    };
    const el = h("div", { class: "cn-tiles", "--n": n });
    for (let i = 0; i < n * n; i++) {
      const c = h("div", { class: "cn-tile", "--i": (i % n) + Math.floor(i / n) });
      paint(c, rand() < mix);
      el.append(c);
      tiles.push(c);
    }
    let last = 0;
    return {
      el,
      reset: () => void (last = 0),
      tick(t) {
        if (t - last < every) return;
        last = t;
        for (let k = 0; k < flips; k++) {
          const c = pick(tiles);
          c.classList.add("flip");
          setTimeout(() => {
            paint(c, rand() < mix);
            c.classList.add("flop");
            setTimeout(() => c.classList.remove("flop"), 260);
          }, 200);
        }
      },
    };
  };
  // Race: two labelled pills, blue "slow" vs green "fast", fill side by side; each fast lap drops an icon into its tray
  // (onFast(count), up to max) and the one slow lap drops one at the end (onSlow), then both reset after `rest` ms.
  /** @param {CracktroDeck.AwRaceOptions} o @returns {CracktroDeck.AwVisual} */
  const awRace = o => {
    const { slow, fast, max = 30, delay = 1100, rest = 1600, sep = "VS", icon = "merge", onSlow, onFast } = o;
    const mark = awIconSvg(icon);
    const lane = (/** @type {string} */ cls, /** @type {string} */ label) => {
      const fill = h("i"),
        tray = h("div", { class: "cn-tray" });
      return { fill, tray, el: h("div", { class: `cn-lane ${cls}` }, h("div", { class: "cn-pill" }, fill, h("span", {}, label)), tray) };
    };
    const a = lane("cn-slow", slow.label),
      b = lane("cn-fast", fast.label);
    let t0 = 0,
      nA = 0,
      nB = 0;
    return {
      el: h("div", { class: "cn-vs" }, a.el, h("b", {}, sep), b.el),
      reset() {
        t0 = 0;
        nA = nB = 0;
        for (const l of [a, b]) {
          l.tray.replaceChildren();
          l.fill.style.width = "0";
        }
      },
      tick(t) {
        if (!t0) t0 = t + delay;
        const lap = slow.ms + rest,
          e = Math.min(t - t0, MAX_LOOPS * lap - 1); // holds both full trays after MAX_LOOPS laps
        if (e < 0) return;
        const loop = e % lap;
        if (loop < 30 && (nA || nB)) {
          nA = nB = 0;
          a.tray.replaceChildren();
          b.tray.replaceChildren();
        }
        const ls = Math.min(loop, slow.ms);
        a.fill.style.width = `${(ls / slow.ms) * 100}%`;
        b.fill.style.width = `${ls >= slow.ms ? 100 : ((ls % fast.ms) / fast.ms) * 100}%`;
        const f = Math.min(max, Math.floor(ls / fast.ms));
        while (nB < f) {
          b.tray.append(mark.cloneNode(true));
          if (onFast) onFast(++nB);
          else nB++;
        }
        if (loop >= slow.ms && !nA) {
          a.tray.append(mark.cloneNode(true));
          nA = 1;
          if (onSlow) onSlow();
        }
      },
    };
  };
  // People policy: the layout's `people` setting, mirrored into the page as <meta name="cracktro-people" content="...">.
  // "mascots" (default, also when the tag is missing) draws every person as mona or ducky and never shows a login;
  // "github" draws people that carry a `login` as @login with their GitHub avatar. aw.who resolves one person.
  /** @type {CracktroDeck.PeopleMode | ""} */
  let awPeopleMode = "";
  /** @returns {CracktroDeck.PeopleMode} */
  const awPeople = () => awPeopleMode || (awPeopleMode = document.querySelector('meta[name="cracktro-people"]')?.getAttribute("content")?.trim() === "github" ? "github" : "mascots");
  const AW_MASCOT_NAMES = { mona: "Mona", ducky: "Ducky" };
  // Avatar base for `people: github` only; mascot decks never request it.
  const AW_GITHUB = "https://github.com/";
  // Legacy GitHub logins may end in or repeat hyphens (for example "Artur-"), so only the first character is restricted.
  const AW_LOGIN = /^[A-Za-z0-9][A-Za-z0-9-]{0,38}$/;
  /** @param {CracktroDeck.AwWho} p @param {number} [i] @returns {CracktroDeck.AwWhoFace} */
  const awWho = (p, i = 0) => {
    const sub = p.role ?? "";
    if (p.engine) return { kind: "engine", engine: p.engine, label: AW_NAMES[p.engine] || p.engine, sub, src: "" };
    if (p.login && awPeople() === "github") {
      if (!AW_LOGIN.test(p.login)) throw new Error(`CracktroDeck.aw: invalid GitHub login "${p.login}"`);
      return { kind: "github", label: `@${p.login}`, sub, src: `${AW_GITHUB}${p.login}.png?size=160` };
    }
    const m = p.mascot || (i % 2 ? "ducky" : "mona");
    if (!AW_AVATARS[m]) throw new Error(`CracktroDeck.aw: unknown mascot "${m}"; people are only the mascots ${Object.keys(AW_AVATARS).join(", ")}`);
    return { kind: "mascot", mascot: m, label: AW_MASCOT_NAMES[m], sub, src: AW_AVATARS[m] };
  };
  // An HTML face for a resolved person: an engine disc with its mark, else a circular avatar image.
  /** @param {CracktroDeck.AwWhoFace} f @param {string} cls */
  const awFace = (f, cls) => {
    if (f.kind === "engine") {
      const d = h("i", { class: `${cls} eng`, style: awAvatarStyle(f.engine || "copilot") });
      d.append(awIconSvg(f.engine || "copilot", awFg(f.engine || "copilot")));
      return d;
    }
    return h("img", { class: cls, src: f.src, alt: "", loading: "lazy", decoding: "async", referrerpolicy: "no-referrer" });
  };
  // mulberry32: a seeded random source for deterministic layouts.
  /** @param {number} seed @returns {() => number} */
  const awRand = seed => {
    let a = seed | 0;
    return () => {
      a = (a + 0x6d2b79f5) | 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  };
  // Flock (boids): agents released over time from the edges of a box steer to their own target while keeping apart
  // from (separation), turning with (alignment) and matching the speed of (speed alignment) neighbours; the social
  // forces fade near the target, so agents whose targets overlap still land. Pure state, no DOM: `onMove` and `onSeat`
  // draw. Speeds are px/s, forces px/s^2 and times ms.
  /** @param {CracktroDeck.AwFlockOptions} o @returns {CracktroDeck.AwFlock} */
  const awFlock = o => {
    const { targets, width, height, edges = ["bottom", "left", "right"], flight = 24, speed = 760, force = 2600, slow = 260, onMove, onSeat } = o;
    const sep = o.separation ?? 46,
      near = o.neighbour ?? Math.max(sep * 2.2, 90),
      fade = o.fade ?? sep * 4,
      margin = o.margin ?? Math.max(width, height) * 0.35;
    const W = { seek: 1, separation: 1.8, alignment: 0.7, speed: 0.5, ...o.weights };
    /** @type {CracktroDeck.AwBoid[]} */
    const boids = targets.map((t, i) => ({ i, tx: t.x, ty: t.y, x: t.x, y: t.y, vx: 0, vy: 0, at: t.at ?? 0, seated: true }));
    /** @type {Map<number, CracktroDeck.AwBoid[]>} */
    const grid = new Map();
    const cell = (/** @type {number} */ x, /** @type {number} */ y) => (Math.floor(y / near) + 512) * 4096 + Math.floor(x / near) + 512;
    let seated = boids.length,
      t0 = -1,
      last = 0;
    const seat = (/** @type {CracktroDeck.AwBoid} */ b) => {
      b.seated = true;
      b.x = b.tx;
      b.y = b.ty;
      b.vx = b.vy = 0;
      seated++;
      onSeat?.(b);
    };
    /** @param {number} ms @param {number} dt */
    const step = (ms, dt) => {
      grid.clear();
      /** @type {CracktroDeck.AwBoid[]} */
      const live = [];
      for (const b of boids)
        if (!b.seated && b.at <= ms) {
          live.push(b);
          const k = cell(b.x, b.y);
          const c = grid.get(k);
          if (c) c.push(b);
          else grid.set(k, [b]);
        }
      for (const b of live) {
        const dx = b.tx - b.x,
          dy = b.ty - b.y,
          d = Math.hypot(dx, dy),
          sp = Math.hypot(b.vx, b.vy);
        if (d < 1.5 && sp < 30) {
          seat(b);
          continue;
        }
        // Arrive: full speed far away, slowing inside `slow`.
        const want = speed * Math.min(1, d / slow);
        let fx = ((dx / (d || 1)) * want - b.vx) * W.seek * 6,
          fy = ((dy / (d || 1)) * want - b.vy) * W.seek * 6;
        const social = Math.min(1, Math.max(0, d / fade - 0.25));
        if (social > 0) {
          let sx = 0,
            sy = 0,
            ax = 0,
            ay = 0,
            as = 0,
            m = 0;
          const cx = Math.floor(b.x / near),
            cy = Math.floor(b.y / near);
          for (let oy = -1; oy <= 1; oy++)
            for (let ox = -1; ox <= 1; ox++) {
              const c = grid.get((cy + oy + 512) * 4096 + cx + ox + 512);
              if (c)
                for (const n of c) {
                  if (n === b) continue;
                  const ex = b.x - n.x,
                    ey = b.y - n.y,
                    e = Math.hypot(ex, ey);
                  if (e >= near) continue;
                  if (e < sep && e > 0) {
                    sx += ((ex / e) * (sep - e)) / sep;
                    sy += ((ey / e) * (sep - e)) / sep;
                  }
                  const ns = Math.hypot(n.vx, n.vy) || 1;
                  ax += n.vx / ns;
                  ay += n.vy / ns;
                  as += ns;
                  m++;
                }
            }
          fx += sx * force * W.separation * social;
          fy += sy * force * W.separation * social;
          if (m) {
            const al = Math.hypot(ax, ay) || 1,
              s0 = sp || 1;
            fx += ((ax / al) * s0 - b.vx) * W.alignment * 4 * social;
            fy += ((ay / al) * s0 - b.vy) * W.alignment * 4 * social;
            const ds = as / m - sp;
            fx += (b.vx / s0) * ds * W.speed * 4 * social;
            fy += (b.vy / s0) * ds * W.speed * 4 * social;
          }
        }
        const f = Math.hypot(fx, fy);
        if (f > force) {
          fx *= force / f;
          fy *= force / f;
        }
        b.vx += fx * dt;
        b.vy += fy * dt;
        const v = Math.hypot(b.vx, b.vy);
        if (v > speed) {
          b.vx *= speed / v;
          b.vy *= speed / v;
        }
        b.x += b.vx * dt;
        b.y += b.vy * dt;
        onMove?.(b);
      }
    };
    /** @type {CracktroDeck.AwFlock} */
    const api = {
      boids,
      get seated() {
        return seated;
      },
      get done() {
        return seated === boids.length;
      },
      reset() {
        const rnd = awRand(o.seed ?? 7);
        t0 = -1;
        seated = 0;
        // Each flight starts as a loose pack well outside the box, heading together for its targets, so separation
        // and alignment play out on the way in rather than only at the seats.
        const per = Math.max(1, flight);
        for (let f = 0; f * per < boids.length; f++) {
          const pack = boids.slice(f * per, (f + 1) * per);
          const edge = edges[f % edges.length];
          const r = sep * Math.sqrt(pack.length) * 0.9,
            out = margin + r + rnd() * margin * 0.5;
          let cx, cy;
          if (edge === "bottom" || edge === "top") {
            cx = width * (0.2 + rnd() * 0.6);
            cy = edge === "bottom" ? height + out : -out;
          } else {
            cx = edge === "left" ? -out : width + out;
            cy = height * (0.2 + rnd() * 0.6);
          }
          const mx = pack.reduce((a, b) => a + b.tx, 0) / pack.length,
            my = pack.reduce((a, b) => a + b.ty, 0) / pack.length,
            hd = Math.hypot(mx - cx, my - cy) || 1;
          for (const b of pack) {
            const a = rnd() * Math.PI * 2,
              q = Math.sqrt(rnd()) * r;
            b.x = cx + Math.cos(a) * q;
            b.y = cy + Math.sin(a) * q;
            b.vx = ((mx - cx) / hd) * speed * 0.6 + (rnd() - 0.5) * 160;
            b.vy = ((my - cy) / hd) * speed * 0.6 + (rnd() - 0.5) * 160;
            b.seated = false;
            onMove?.(b);
          }
        }
      },
      settle() {
        for (const b of boids) if (!b.seated) seat(b);
      },
      step(ms, dt) {
        step(ms, dt);
      },
      tick(t) {
        if (seated === boids.length) return true;
        if (t0 < 0) t0 = last = t;
        // A long gap (a still export runs the clock ahead, or the tab slept) lands everyone at once.
        if (t - last > 1000) {
          api.settle();
          return true;
        }
        for (let dt = (t - last) / 1000; dt > 0; dt -= 1 / 60) step(t - t0, Math.min(dt, 1 / 60));
        last = t;
        return seated === boids.length;
      },
    };
    return api;
  };
  // Community grid fit: the largest avatar (min..max) whose rows hold every group stacked top to bottom; when even
  // `min` overflows, avatars keep `min` and overlap by shrinking the step between neighbours.
  /** @param {{ width: number, height: number, counts: readonly number[], head: number, gap: number, min: number, max: number }} o */
  const awCommunityFit = ({ width, height, counts, head, gap, min, max }) => {
    const gut = (/** @type {number} */ s) => Math.max(2, Math.round(s * 0.12));
    const need = (/** @type {number} */ size, /** @type {number} */ step) => {
      const cols = Math.max(1, Math.floor((width - size) / step) + 1);
      const h = counts.reduce((a, n) => a + head + (n ? (Math.ceil(n / cols) - 1) * step + size : 0), 0) + gap * Math.max(0, counts.length - 1);
      return { cols, h };
    };
    const fits = (/** @type {number} */ s, /** @type {number} */ d) => need(s, d).h <= height;
    let size = min,
      step = min + gut(min);
    if (fits(size, step)) {
      let lo = min,
        hi = Math.max(min, max);
      for (let k = 0; k < 24; k++) {
        const mid = (lo + hi) / 2;
        if (fits(mid, mid + gut(mid))) lo = mid;
        else hi = mid;
      }
      size = Math.max(min, Math.floor(lo));
      step = size + gut(size);
    } else {
      let lo = Math.max(1, min * 0.2),
        hi = step;
      for (let k = 0; k < 24; k++) {
        const mid = (lo + hi) / 2;
        if (fits(min, mid)) lo = mid;
        else hi = mid;
      }
      step = Math.floor(lo * 100) / 100;
    }
    return { size, step, cols: need(size, step).cols, overlap: step < size };
  };
  // Community (`aw.crew` with `layout: "community"`): the contributor wall of an open-source README. Each group is a
  // labelled block of round avatars filling the width; avatars never shrink below `min` and overlap instead. Images
  // load only on the first reset() or tick(), so a deck does not fetch hundreds of avatars before the slide shows.
  /** @param {CracktroDeck.AwCrewOptions} o @returns {CracktroDeck.AwVisual} */
  const awCommunity = o => {
    const { groups, width = 1680, height = 620, gap = 28, cell: max = 96, min = 40 } = o;
    const HEAD = 52;
    const fit = awCommunityFit({ width, height, counts: groups.map(g => g.members.length), head: HEAD, gap, min, max });
    const { size, step, cols } = fit;
    const used = Math.min(cols, Math.max(1, ...groups.map(g => g.members.length)));
    const blockW = (used - 1) * step + size;
    const left = (width - blockW) / 2;
    // Request about twice the drawn size (GitHub serves square avatars at any `size`).
    const px = Math.min(460, Math.max(40, Math.ceil((size * 2) / 20) * 20));
    const el = h("div", { class: "cw cw-comm" + (fit.overlap ? " cw-lap" : ""), style: `width:${width}px;height:${height}px;--sz:${size}px` });
    /** @type {HTMLImageElement[]} */
    const imgs = [];
    // Entrance: a flock (awFlock) from the bottom, left and right edges, released in list order; each member settles
    // into its seat and the group count climbs as it does.
    /** @type {HTMLElement[]} */
    const cells = [];
    /** @type {number[]} */
    const groupOf = [];
    /** @type {{ x: number, y: number, at: number }[]} */
    const targets = [];
    /** @type {{ span: HTMLElement, total: number, seated: number }[]} */
    const tallies = [];
    const total = groups.reduce((a, g) => a + g.members.length, 0);
    const RELEASE = Math.min(14, 2600 / Math.max(1, total));
    let top = 0,
      n = 0;
    groups.forEach((g, gi) => {
      const c = g.color || "#4493f8";
      const span = h("span", {}, String(g.members.length));
      el.append(h("div", { class: "cw-ch", style: `left:${left}px;top:${top}px;width:${blockW}px;--c:${c};--i:${gi}` }, h("b", {}, g.name), span));
      top += HEAD;
      const rows = Math.ceil(g.members.length / cols);
      g.members.forEach((m, j) => {
        const f = awWho(m, n);
        let face;
        if (f.kind === "engine") face = awFace(f, "cw-af");
        else {
          const img = h("img", { class: "cw-af", alt: "", loading: "lazy", decoding: "async", referrerpolicy: "no-referrer" });
          img.dataset.src = f.kind === "github" ? f.src.replace(/size=\d+$/, `size=${px}`) : f.src;
          img.addEventListener("error", () => img.remove(), { once: true });
          imgs.push(img);
          face = img;
        }
        const r = Math.floor(j / cols),
          x = left + (j % cols) * step,
          y = top + r * step;
        const a = h(
            "div",
            {
              class: "cw-a",
              style:
                `left:${x.toFixed(1)}px;top:${y.toFixed(1)}px;--c:${c}`,
              title: [f.label, f.sub].filter(Boolean).join(" · "),
            },
            face
          );
        el.append(a);
        cells.push(a);
        groupOf.push(gi);
        targets.push({ x, y, at: n * RELEASE });
        n++;
      });
      tallies.push({ span, total: g.members.length, seated: 0 });
      top += (rows ? (rows - 1) * step + size : 0) + gap;
    });
    let loaded = false;
    const load = () => {
      if (loaded) return;
      loaded = true;
      for (const img of imgs) if (img.dataset.src) img.src = img.dataset.src;
    };
    const show = () => {
      for (const g of tallies) {
        const s = String(g.seated);
        if (g.span.textContent !== s) g.span.textContent = s;
      }
    };
    const flock = awFlock({
      targets,
      width,
      height,
      seed: o.seed,
      separation: size * 1.15,
      onMove(b) {
        const a = cells[b.i].style;
        a.opacity = "";
        a.translate = `${(b.x - b.tx).toFixed(1)}px ${(b.y - b.ty).toFixed(1)}px`;
        a.rotate = `${Math.max(-18, Math.min(18, b.vx * 0.03)).toFixed(1)}deg`;
      },
      onSeat(b) {
        const a = cells[b.i].style;
        a.translate = a.rotate = a.opacity = "";
        tallies[groupOf[b.i]].seated++;
      },
    });
    const settle = () => {
      flock.settle();
      show();
    };
    return {
      el,
      reset() {
        load();
        if (reducedMotion()) return settle();
        for (const g of tallies) g.seated = 0;
        flock.reset();
        // Waiting members stay hidden off-stage until their release.
        for (const c of cells) c.style.opacity = "0";
        show();
      },
      tick(t) {
        load();
        if (reducedMotion()) return settle();
        if (flock.done) return;
        flock.tick(t);
        show();
      },
    };
  };
  // Crew (teams): people (and engine agents) as floating bubbles grouped in labelled, tinted boxes, or in labelled rows
  // (`layout: "rows"`), or a contributor wall (`layout: "community"`, see awCommunity). Bubbles pop in staggered, spring to their home cell with a slow wobble, push apart and dodge
  // the pointer; with reduced motion they sit still. Sizes follow `weight`, spinning rings `colors` (a conic ring of
  // several hues, keyed by `legend`) or the group colour. A group may name a `host` (lead) shown as a chip in its
  // header; with `stack`, consecutive one-person groups share a column. People resolve through aw.who.
  /** @param {CracktroDeck.AwCrewOptions} o @returns {CracktroDeck.AwVisual} */
  const awCrew = o => {
    const { groups, width = 1680, height = 620, gap = 36, cell: maxCell = 210, seed = 0x63726577, layout = "clusters", stack = false, legend } = o;
    if (!groups.length) throw new Error("CracktroDeck.aw.crew: no groups");
    if (layout === "community") return awCommunity(o);
    const rowsLayout = layout === "rows";
    const PAD = 22,
      BOXGAP = 20,
      LAB = 58,
      TAG = 240;
    const heads = groups.map(g => (g.host && !rowsLayout ? 112 : 54));
    const cols = groups.map(g => Math.max(1, Math.min(g.members.length, g.cols ?? Math.min(4, Math.ceil(g.members.length / 2)))));
    const rows = groups.map((g, i) => Math.ceil(g.members.length / cols[i]));
    /** @type {{ gi: number[], cols: number }[]} */
    const columns = [];
    groups.forEach((g, gi) => {
      const prev = columns[columns.length - 1];
      const solo = stack && g.members.length === 1;
      if (solo && prev && prev.cols === 1 && prev.gi.length < 2 && groups[prev.gi[0]].members.length === 1) prev.gi.push(gi);
      else columns.push({ gi: [gi], cols: cols[gi] });
    });
    const totalCols = columns.reduce((a, c) => a + c.cols, 0);
    const fitH = Math.min(
      ...columns.map(c => (height - c.gi.reduce((a, gi) => a + heads[gi] + PAD, 0) - BOXGAP * (c.gi.length - 1)) / c.gi.reduce((a, gi) => a + rows[gi], 0) - LAB)
    );
    const maxW = Math.max(1, ...groups.flatMap(g => g.members.map(m => m.weight ?? 1)));
    const el = h("div", { class: "cw" + (rowsLayout ? " cw-rows" : ""), style: `width:${width}px;height:${height}px` });
    if (legend && legend.length)
      el.append(
        h(
          "div",
          { class: "cw-key" },
          legend.map((k, i) => h("span", { style: `--i:${i};--c:${k.color}` }, h("i", {}), k.label))
        )
      );
    /** @param {CracktroDeck.AwCrewGroup} g @param {number} i */
    const hostChip = (g, i) => {
      if (!g.host) return null;
      const f = awWho(g.host, i);
      return h("div", { class: "cw-host", title: [f.label, f.sub].filter(Boolean).join(" · ") }, awFace(f, "cw-hf"), h("div", {}, h("span", {}, g.hostLabel ?? "Hosted by"), h("b", {}, f.label)));
    };
    /** @type {{ el: HTMLElement, hx: number, hy: number, x: number, y: number, vx: number, vy: number, r: number, ph: number, f: number }[]} */
    const bubbles = [];
    let n = 0;
    /** @param {CracktroDeck.AwCrewMember} m @param {string} c @param {number} cell @param {number} hx @param {number} hy */
    const bubble = (m, c, cell, hx, hy) => {
      const face = awWho(m, n);
      const r = cell * (0.27 + 0.13 * Math.sqrt((m.weight ?? 1) / maxW));
      const ring = (m.colors && m.colors.length ? m.colors : [c]).slice(0, 8);
      const conic =
        ring.length > 1
          ? `conic-gradient(${ring.map((k, i) => `${k} ${(i / ring.length) * 360}deg ${((i + 1) / ring.length) * 360}deg`).join(",")})`
          : `conic-gradient(${ring[0]}, transparent 70%, ${ring[0]})`;
      const b = h(
        "div",
        { class: "cw-b", style: `width:${2 * r}px;height:${2 * r}px;--ring:${conic};--c:${c};--i:${n};--spin:${5 + (n % 4)}s`, title: [face.label, face.sub].filter(Boolean).join(" · ") },
        h("i", { class: "cw-ring" }),
        awFace(face, "cw-face"),
        h("div", { class: "cw-l" }, h("b", { class: face.label.length > 11 ? "long" : "" }, face.label), face.sub ? h("span", {}, face.sub) : null)
      );
      el.append(b);
      bubbles.push({ el: b, hx, hy, x: hx, y: hy, vx: 0, vy: 0, r, ph: 0, f: 0 });
      n++;
    };
    if (rowsLayout) {
      // One labelled row per group, members evenly spaced with a gentle zigzag.
      const rowH = height / groups.length;
      groups.forEach((g, gi) => {
        const c = g.color || "#4493f8",
          k = g.members.length;
        const step = Math.min(maxCell * 1.9, (width - TAG) / Math.max(1, k));
        const cell = Math.min(maxCell, step, rowH - LAB);
        const cy = gi * rowH + (rowH - LAB) / 2;
        el.append(h("div", { class: "cw-tag", style: `top:${cy}px;--c:${c};--i:${gi}` }, h("b", {}, g.name), h("span", {}, String(k)), hostChip(g, gi)));
        const x0 = TAG + (width - TAG - step * k) / 2 + step / 2;
        g.members.forEach((m, j) => bubble(m, c, cell, x0 + j * step, cy + (j % 2 ? cell * 0.08 : -cell * 0.04)));
      });
    } else {
      const cell = Math.min(maxCell, (width - gap * (columns.length - 1) - 2 * PAD * columns.length) / totalCols, fitH);
      const usedW = totalCols * cell + columns.length * 2 * PAD + gap * (columns.length - 1);
      let left = (width - usedW) / 2,
        bi = 0;
      for (const column of columns) {
        const bw = column.cols * cell + 2 * PAD;
        const hs = column.gi.map(gi => heads[gi] + rows[gi] * (cell + LAB) + PAD / 2);
        let top = (height - hs.reduce((a, b) => a + b, 0) - BOXGAP * (hs.length - 1)) / 2;
        column.gi.forEach((gi, si) => {
          const g = groups[gi],
            c = g.color || "#4493f8",
            bh = hs[si];
          el.append(
            h(
              "div",
              { class: "cw-box", style: `left:${left}px;top:${top}px;width:${bw}px;height:${bh}px;--c:${c};--i:${bi++}` },
              h("b", {}, g.name),
              h("span", {}, String(g.members.length)),
              hostChip(g, gi)
            )
          );
          g.members.forEach((m, mi) => {
            const col = mi % cols[gi],
              row = Math.floor(mi / cols[gi]);
            const inRow = Math.min(cols[gi], g.members.length - row * cols[gi]);
            bubble(m, c, cell, left + PAD + (col + (column.cols - inRow) / 2 + 0.5) * cell, top + heads[gi] + row * (cell + LAB) + cell / 2);
          });
          top += bh + BOXGAP;
        });
        left += bw + gap;
      }
    }
    /** @type {{ x: number, y: number } | null} */
    let mouse = null,
      last = 0,
      still = false;
    el.addEventListener("pointermove", e => {
      const rect = el.getBoundingClientRect();
      if (!rect.width) return;
      const k = el.offsetWidth / rect.width;
      mouse = { x: (e.clientX - rect.left) * k, y: (e.clientY - rect.top) * k };
    });
    el.addEventListener("pointerleave", () => void (mouse = null));
    const place = () => {
      for (const b of bubbles) b.el.style.transform = `translate(${(b.x - b.r).toFixed(1)}px,${(b.y - b.r).toFixed(1)}px)`;
    };
    const reset = () => {
      const rand = awRand(seed);
      still = reducedMotion();
      last = 0;
      mouse = null;
      for (const b of bubbles) {
        b.ph = rand() * Math.PI * 2;
        b.f = 0.6 + rand() * 0.6;
        b.vx = b.vy = 0;
        b.x = still ? b.hx : width / 2 + (rand() - 0.5) * 120;
        b.y = still ? b.hy : height / 2 + (rand() - 0.5) * 80;
      }
      place();
    };
    reset();
    return {
      el,
      reset,
      tick(t) {
        if (reducedMotion()) {
          if (!still) {
            still = true;
            for (const b of bubbles) Object.assign(b, { x: b.hx, y: b.hy, vx: 0, vy: 0 });
            place();
          }
          return;
        }
        still = false;
        const dt = Math.max(0, Math.min(0.05, last ? (t - last) / 1000 : 1 / 60));
        last = t;
        const s = t / 1000,
          damp = Math.pow(0.86, dt * 60);
        for (const b of bubbles) {
          let ax = (b.hx + Math.sin(s * b.f + b.ph) * 5 - b.x) * 60,
            ay = (b.hy + Math.cos(s * b.f * 0.8 + b.ph) * 4 - b.y) * 60;
          if (mouse) {
            const dx = b.x - mouse.x,
              dy = b.y - mouse.y,
              d = Math.hypot(dx, dy) || 1,
              push = b.r + 120;
            if (d < push) {
              const f = ((push - d) / push) * 9000;
              ax += (dx / d) * f;
              ay += (dy / d) * f;
            }
          }
          b.vx = (b.vx + ax * dt) * damp;
          b.vy = (b.vy + ay * dt) * damp;
        }
        for (let i = 0; i < bubbles.length; i++)
          for (let j = i + 1; j < bubbles.length; j++) {
            const a = bubbles[i],
              c = bubbles[j],
              dx = c.x - a.x,
              dy = c.y - a.y,
              d = Math.hypot(dx, dy) || 1,
              min = a.r + c.r + 14;
            if (d < min) {
              const k = ((min - d) / d) * 0.5 * 30;
              a.vx -= dx * k * dt;
              a.vy -= dy * k * dt;
              c.vx += dx * k * dt;
              c.vy += dy * k * dt;
            }
          }
        for (const b of bubbles) {
          b.x += b.vx * dt;
          b.y += b.vy * dt;
        }
        place();
      },
    };
  };
  // History: a horizontal, scrolling timeline of dated events. Gaps between events are compressed (sqrt of the day gap,
  // clamped), cards alternate above and below the axis (two levels when crowded), month ticks label the axis and a big
  // outlined month follows the playhead. next()/prev() glide the playhead stop by stop (one per event, then the end);
  // play() autoplays at `speed` px/s; key() handles A (play/pause) and . (finish), leaving P, Home and End to the deck.
  // Events may carry a person (aw.who).
  const AW_MON = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
  const awDay = (/** @type {string | number} */ d) => Math.floor((typeof d === "number" ? d : Date.parse(`${d}T00:00:00Z`)) / 864e5);
  /** @param {CracktroDeck.AwHistoryOptions} o @returns {CracktroDeck.AwHistory} */
  const awHistory = o => {
    const { width = 1920, height = 700, start = 260, axis = Math.round(height / 2), stems = [44, 196], minGap = 170, maxGap = 560, scale = 30, speed = 220, lead = 0.62, label, onEvent, onProgress } = o;
    const evs = o.events.map((e, i) => ({ ...e, day: awDay(e.date), x: 0, up: false, lv: 1, on: false, el: /** @type {HTMLElement | null} */ null, src: i })).sort((a, b) => a.day - b.day || a.src - b.src);
    if (!evs.length) throw new Error("CracktroDeck.aw.history: no events");
    for (const e of evs) if (!Number.isFinite(e.day)) throw new Error(`CracktroDeck.aw.history: invalid date "${e.date}"`);
    let x = start;
    /** @type {Record<string, { x: number, lv: number }>} */
    const lastSide = { up: { x: -1e9, lv: 2 }, down: { x: -1e9, lv: 2 } };
    evs.forEach((e, i) => {
      if (i) x += Math.min(minGap + Math.sqrt(e.day - evs[i - 1].day) * scale, maxGap);
      e.x = x;
      e.up = i % 2 === 0;
      const side = lastSide[e.up ? "up" : "down"];
      e.lv = e.x - side.x < 420 && side.lv === 1 ? 2 : 1;
      lastSide[e.up ? "up" : "down"] = { x: e.x, lv: e.lv };
    });
    const end = x + 240;
    const stops = [...evs.map(e => e.x), end];
    const xOf = (/** @type {number} */ day) => {
      if (day <= evs[0].day) return evs[0].x;
      for (let i = 1; i < evs.length; i++) if (day <= evs[i].day) return evs[i - 1].x + ((evs[i].x - evs[i - 1].x) * (day - evs[i - 1].day)) / (evs[i].day - evs[i - 1].day || 1);
      return evs[evs.length - 1].x;
    };
    const dayOf = (/** @type {number} */ px) => {
      if (px <= evs[0].x) return evs[0].day;
      for (let i = 1; i < evs.length; i++) if (px <= evs[i].x) return evs[i - 1].day + ((evs[i].day - evs[i - 1].day) * (px - evs[i - 1].x)) / (evs[i].x - evs[i - 1].x || 1);
      return evs[evs.length - 1].day;
    };
    const fmtDay = (/** @type {number} */ d) => {
      const t = new Date(d * 864e5);
      return `${t.getUTCDate()} ${AW_MON[t.getUTCMonth()]} ${t.getUTCFullYear()}`;
    };
    const track = h("div", { class: "hs-track", style: `width:${end + 200}px;--axis:${axis}px` });
    const fill = h("i", { class: "hs-fill", style: `left:${start - 80}px` });
    const head = h("i", { class: "hs-head" });
    track.append(h("i", { class: "hs-axis", style: `left:${start - 80}px;width:${end - start + 80}px` }), fill);
    // month ticks; January ticks carry the year
    const d0 = new Date(evs[0].day * 864e5),
      dN = evs[evs.length - 1].day;
    let lastTick = -1e9;
    for (let y = d0.getUTCFullYear(), m = d0.getUTCMonth() + 1; ; m++) {
      const day = awDay(Date.UTC(y, m, 1));
      if (day > dN) break;
      const tx = xOf(day);
      if (tx - lastTick < 80) continue;
      lastTick = tx;
      const mon = new Date(day * 864e5).getUTCMonth();
      track.append(h("i", { class: `hs-tick${mon === 0 ? " yr" : ""}`, style: `left:${tx}px` }, h("span", {}, mon === 0 ? String(new Date(day * 864e5).getUTCFullYear()) : AW_MON[mon])));
    }
    evs.forEach((e, i) => {
      const stem = stems[e.lv - 1] ?? stems[0];
      const face = e.who ? awWho(e.who, i) : null;
      const card = h(
        "div",
        { class: `hs-card ${e.up ? "up" : "down"}${e.big ? " big" : ""}`, style: `${e.up ? "bottom" : "top"}:${stem}px` },
        face ? awFace(face, "hs-face") : null,
        h(
          "div",
          { class: "hs-txt" },
          h("time", { datetime: new Date(e.day * 864e5).toISOString().slice(0, 10) }, fmtDay(e.day)),
          h("b", {}, e.title),
          e.sub ? h("span", {}, e.sub) : null,
          face ? h("span", { class: "hs-who" }, face.label) : null
        )
      );
      e.el = h("div", { class: "hs-ev", style: `left:${e.x}px${e.color ? `;--c:${e.color}` : ""}` }, h("i", { class: `hs-stem ${e.up ? "up" : "down"}`, style: `height:${stem}px` }), h("i", { class: "hs-dot" }), card);
      track.append(e.el);
    });
    track.append(head);
    const date = h("div", { class: "hs-date", "aria-hidden": "true" });
    const el = h("div", { class: "hs", style: `width:${width}px;height:${height}px`, role: "img", "aria-label": label || evs.map(e => `${fmtDay(e.day)}: ${e.title}`).join("; ") }, date, track);
    let k = -1,
      px = start - 60,
      target = px,
      auto = false,
      last = 0,
      shown = NaN,
      month = "";
    const draw = (/** @type {boolean} */ quiet) => {
      for (let i = 0; i < evs.length; i++) {
        const e = evs[i],
          on = px >= e.x - 1;
        if (on === e.on) continue;
        e.on = on;
        e.el?.classList.toggle("on", on);
        if (on && !quiet && onEvent) onEvent(e, i);
      }
      const sc = Math.max(0, Math.min(px - width * lead, end + 200 - width));
      track.style.transform = `translateX(${(-sc).toFixed(1)}px)`;
      fill.style.width = `${Math.max(0, px - start + 80).toFixed(1)}px`;
      head.style.left = `${px.toFixed(1)}px`;
      const dd = new Date(dayOf(px) * 864e5);
      const mm = `${AW_MON[dd.getUTCMonth()]} ${dd.getUTCFullYear()}`;
      if (mm !== month) {
        month = mm;
        date.textContent = mm;
        date.classList.remove("flip");
        void date.offsetWidth;
        date.classList.add("flip");
      }
      if (px !== shown) {
        shown = px;
        if (onProgress) onProgress(Math.max(0, Math.min(1, (px - start) / (end - start))), Math.round(dayOf(px)) * 864e5);
      }
    };
    const go = (/** @type {number} */ i) => {
      k = Math.max(-1, Math.min(stops.length - 1, i));
      target = k < 0 ? start - 60 : stops[k];
    };
    /** @type {CracktroDeck.AwHistory} */
    const api = {
      el,
      stops: stops.length,
      reset(dir = 1) {
        auto = false;
        last = 0;
        go(dir < 0 ? stops.length - 1 : -1);
        px = target;
        draw(true);
      },
      tick(t) {
        const dt = Math.min(0.05, last ? (t - last) / 1000 : 1 / 60);
        last = t;
        if (px === target) return;
        const d = target - px;
        const v = auto ? speed : Math.max(100, Math.min(900, Math.abs(d) * 2.6));
        px = reducedMotion() ? target : px + Math.sign(d) * Math.min(Math.abs(d), v * dt);
        if (auto) {
          while (k + 1 < stops.length && px >= stops[k + 1]) k++;
          if (px === target) auto = false;
        }
        draw(false);
      },
      next() {
        if (auto) {
          auto = false;
          target = px;
          return true;
        }
        if (k >= stops.length - 1) return false;
        go(k + 1);
        return true;
      },
      prev() {
        auto = false;
        if (k < 0 && px <= start - 60) return false;
        go(px > (stops[k] ?? start - 60) + 1 ? k : k - 1);
        return true;
      },
      play(on = !auto) {
        auto = on;
        if (on) {
          if (k >= stops.length - 1 && px >= end) (go(-1), (px = target));
          k = -1;
          while (k + 1 < stops.length && stops[k + 1] <= px) k++;
          target = end;
        } else target = px;
      },
      key(e) {
        if (e.metaKey || e.ctrlKey || e.altKey) return false;
        if (e.key === "a" || e.key === "A") return (api.play(), true);
        if (e.key === ".") return (go(stops.length - 1), (auto = false), true);
        return false;
      },
      at: () => k,
      // → presses from the start: one per stop; while playing, → only stops the play, so a step is still pending
      steps: () => [auto ? Math.min(k + 1, stops.length - 1) : k + 1, stops.length],
    };
    api.reset(1);
    return api;
  };

  // aw.activity: a GitHub Insights-style contribution grid, one square per day (weeks as columns, Sunday on top),
  // shaded in four quartile levels of the non-zero days like GitHub's graph; show(date) fills it up to that day with
  // the newest days glowing and a running total, so it can follow aw.history's onProgress date.
  const AW_GREENS = ["#161b22", "#0e4429", "#006d32", "#26a641", "#39d353"];
  /** @param {CracktroDeck.AwActivityOptions} o @returns {CracktroDeck.AwActivity} */
  const awActivity = o => {
    const { counts, cell = 11, gap = 3, colors = AW_GREENS, caption = "", unit = "", label } = o;
    const day0 = awDay(o.start),
      n = counts.length;
    if (!Number.isFinite(day0)) throw new Error(`CracktroDeck.aw.activity: invalid start "${o.start}"`);
    if (!n || counts.some(c => !(c >= 0))) throw new Error("CracktroDeck.aw.activity: counts must be non-negative numbers");
    const nz = counts.filter(c => c > 0).sort((a, b) => a - b);
    const q = (/** @type {number} */ f) => nz[Math.floor(f * (nz.length - 1))] ?? 1;
    const cuts = [q(0.25), q(0.5), q(0.75)];
    const level = (/** @type {number} */ c) => (c <= 0 ? 0 : c <= cuts[0] ? 1 : c <= cuts[1] ? 2 : c <= cuts[2] ? 3 : 4);
    const sums = counts.reduce((a, c, i) => (a.push((a[i - 1] ?? 0) + c), a), /** @type {number[]} */ []);
    const wd = new Date(day0 * 864e5).getUTCDay(),
      step = cell + gap,
      weeks = Math.ceil((n + wd) / 7),
      w = weeks * step - gap,
      ht = 7 * step - gap;
    const rects = counts.map((c, i) => svgElement("rect", { class: "ac-c off", x: Math.floor((i + wd) / 7) * step, y: ((i + wd) % 7) * step, width: cell, height: cell, rx: 2, fill: colors[level(c)] }));
    const svgEl = awSvg({ cls: "ac-g", viewBox: `0 0 ${w} ${ht}` }, rects);
    svgEl.setAttribute("width", String(w));
    svgEl.setAttribute("height", String(ht));
    svgEl.setAttribute("aria-hidden", "true");
    const cells = /** @type {SVGRectElement[]} */ [...svgEl.children];
    const nf = new Intl.NumberFormat("en-US");
    const num = h("b", {}, "0");
    const fmt = (/** @type {number} */ d) => {
      const t = new Date(d * 864e5);
      return `${t.getUTCDate()} ${AW_MON[t.getUTCMonth()]} ${t.getUTCFullYear()}`;
    };
    const el = h(
      "div",
      { class: "ac", role: "img", "aria-label": label || `${caption || "Activity"}: ${nf.format(sums[n - 1])}${unit ? ` ${unit}` : ""}, ${fmt(day0)} to ${fmt(day0 + n - 1)}` },
      svgEl,
      h("div", { class: "ac-cap" }, h("span", {}, caption), h("span", { class: "ac-n" }, num, unit ? ` ${unit}` : ""))
    );
    let cur = -1;
    /** @type {number[]} */
    let hot = [];
    /** @type {CracktroDeck.AwActivity} */
    const api = {
      el,
      days: n,
      show(date) {
        const i = date == null ? n - 1 : Math.max(-1, Math.min(n - 1, awDay(date) - day0));
        if (Number.isNaN(i)) throw new Error(`CracktroDeck.aw.activity: invalid date "${date}"`);
        if (i === cur) return;
        for (let j = Math.min(cur, i) + 1; j <= Math.max(cur, i); j++) cells[j].classList.toggle("off", j > i);
        for (const j of hot) cells[j].classList.remove("hot");
        hot = i >= 0 && i < n - 1 ? [i - 2, i - 1, i].filter(j => j >= 0) : [];
        for (const j of hot) cells[j].classList.add("hot");
        cur = i;
        num.textContent = nf.format(i < 0 ? 0 : sums[i]);
        el.classList.toggle("on", i >= 0);
      },
      shown: () => cur + 1,
    };
    api.show(-Infinity);
    return api;
  };
  const aw = Object.freeze({
    engines: Object.freeze([...AW_ENGINES]),
    names: Object.freeze({ ...AW_NAMES }),
    brands: /** @type {CracktroDeck.AW["brands"]} */ (Object.freeze(Object.fromEntries(Object.entries(AW_BRAND).map(([k, v]) => [k, Object.freeze({ ...v })])))),
    icons: /** @type {Readonly<Record<keyof typeof AW_ICONS, readonly string[]>>} */ (Object.freeze(Object.fromEntries(Object.entries(AW_ICONS).map(([k, v]) => [k, Object.freeze([...v])])))),
    avatars: Object.freeze({ ...AW_AVATARS }),
    esc: awEsc,
    brand: awBrand,
    name: n => AW_NAMES[n] || n,
    disc: awDisc,
    fg: awFg,
    mark: awMark,
    avatarStyle: awAvatarStyle,
    pickEngine: awPickEngine,
    enginesMode: awEnginesPolicy,
    tourEngine: () => awTourEngine || null,
    grid: awGrid,
    icon: awIcon,
    iconSvg: awIconSvg,
    agent: awAgent,
    badge: awBadge,
    person: awPerson,
    developer: o => awPerson({ ...o, role: "developer" }),
    maintainer: o => awPerson({ ...o, role: "maintainer" }),
    contributor: o => awPerson({ ...o, role: "community" }),
    avatarClip: awAvatarClip,
    box: awBox,
    pill: awPill,
    chip: awChip,
    arrow: awArrow,
    arrows: awArrows,
    wire: awWire,
    svg: awSvg,
    lanes: awLanes,
    edges: awEdges,
    ease: awEase,
    timeline: awTimeline,
    process: awProcess,
    cues: awCues,
    concept: awConcept,
    conceptTheme: awConceptTheme,
    tiles: awTiles,
    race: awRace,
    people: awPeople,
    // a method rather than a key-value pair: talk.spec.ts rejects a "who" key in deck sources as person data
    who(/** @type {CracktroDeck.AwWho} */ p, /** @type {number | undefined} */ i) {
      return awWho(p, i);
    },
    rand: awRand,
    flock: awFlock,
    history: awHistory,
    activity: awActivity,
    crew: awCrew,
  });

  // ---------- synth ----------
  // synth(def) builds a CracktroDeck.Sound from a declaration: a tiny WebAudio synth with shared voices (tone, bell,
  // pad, osc, click, whoosh), a per-slide bus and the mute, skin and in-slide cue rules every deck needs. `def` (or a
  // function of the voice kit returning it) names band music and in-slide sounds as event lists or functions; see
  // runtime.d.ts SynthDef. Nothing touches WebAudio until the first unmuted sound, so a muted deck costs nothing.
  /**
   * @param {CracktroDeck.SynthDef | ((kit: CracktroDeck.SynthKit) => CracktroDeck.SynthDef)} [def]
   * @returns {CracktroDeck.Sound & Record<string, any>}
   */
  const synth = (def = {}) => {
    // `out` is the current slide's bus; cut() fades and replaces it on every slide change, so long themes and drones
    // scheduled for one slide never leak into the next. `master` persists (delay and compressor); `dry` skips the echo.
    let ac = null,
      master = null,
      out = null,
      dry = null,
      fbG = null,
      wetG = null,
      tr = 0, // semitone shift for tone/bell/pad while a band's music is scheduled
      sk = {}, // the active skin's sound style (theme()): { wave, bell, detune, transpose, music, echo, volume, ui }
      ui = null, // button-feedback bus into `dry`, scaled by the skin's `ui` and `volume`
      bus = null, // set while a ui sound schedules its events, so they land on the ui bus
      played = 0, // sounds requested so far; a click that already made one gets no extra button tick
      cueSince = 0,
      noiseBuf = null;
    const SCALE = [0, 2, 4, 7, 9, 12, 14, 16, 19, 21];
    const hz = m => 440 * 2 ** ((m - 69) / 12);
    const mix = () => {
      if (!ac) return;
      const echo = Math.max(0, sk.echo ?? 1);
      master.gain.value = 0.5 * Math.max(0, sk.volume ?? 1);
      fbG.gain.value = Math.min(0.85, 0.38 * echo);
      wetG.gain.value = 0.32 * echo;
      ui.gain.value = Math.max(0, sk.ui ?? 1) * Math.max(0, sk.volume ?? 1);
    };
    const init = () => {
      if (ac) {
        if (ac.state === "suspended") ac.resume();
        return ac;
      }
      const AC = window.AudioContext || /** @type {any} */ (window).webkitAudioContext;
      if (!AC) return null;
      ac = new AC();
      master = ac.createGain();
      master.gain.value = 0.5;
      out = ac.createGain();
      out.connect(master);
      const comp = ac.createDynamicsCompressor();
      dry = ac.createGain();
      dry.gain.value = 0.5;
      dry.connect(comp);
      const dl = ac.createDelay(1),
        fb = ac.createGain(),
        wet = ac.createGain(),
        lp = ac.createBiquadFilter();
      dl.delayTime.value = 0.27;
      fb.gain.value = 0.38;
      wet.gain.value = 0.32;
      lp.type = "lowpass";
      lp.frequency.value = 2600;
      master.connect(comp);
      master.connect(dl);
      dl.connect(lp);
      lp.connect(fb);
      fb.connect(dl);
      lp.connect(wet);
      wet.connect(comp);
      comp.connect(ac.destination);
      fbG = fb;
      wetG = wet;
      ui = ac.createGain();
      ui.connect(dry);
      mix();
      return ac;
    };
    const cut = () => {
      if (!ac) return;
      cueSince = ac.currentTime;
      const old = out,
        t = ac.currentTime;
      old.gain.cancelScheduledValues(t);
      old.gain.setValueAtTime(old.gain.value, t);
      old.gain.linearRampToValueAtTime(0, t + 0.25);
      setTimeout(() => old.disconnect(), 400);
      out = ac.createGain();
      out.connect(master);
    };
    const noise = () => {
      if (noiseBuf) return noiseBuf;
      noiseBuf = ac.createBuffer(1, ac.sampleRate, ac.sampleRate);
      const d = noiseBuf.getChannelData(0);
      for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
      return noiseBuf;
    };
    // A GainNode passes at full gain (1) until its first scheduled event, so silence it right away:
    // a source started before `t` must not blast an unshaped burst into the speaker.
    const env = (g, t, a, peak, rel) => {
      g.gain.value = 0.0001;
      g.gain.setValueAtTime(0.0001, t);
      g.gain.exponentialRampToValueAtTime(peak, t + a);
      g.gain.exponentialRampToValueAtTime(0.0001, t + a + rel);
    };
    const tone = (m, t, { type = "triangle", dur = 0.5, vol = 0.18, cutoff = 3000, detune = 7, dest = out } = {}) => {
      const f = ac.createBiquadFilter(),
        g = ac.createGain();
      f.type = "lowpass";
      f.Q.value = 6;
      f.frequency.setValueAtTime(cutoff, t);
      f.frequency.exponentialRampToValueAtTime(400, t + dur);
      [-detune, detune].forEach(dt => {
        const o = ac.createOscillator();
        o.type = sk.wave || type;
        o.frequency.value = hz(m + tr);
        o.detune.value = dt * (sk.detune ?? 1);
        o.connect(f);
        o.start(t);
        o.stop(t + dur + 0.05);
      });
      f.connect(g);
      g.connect(dest);
      env(g, t, 0.008, vol, dur);
    };
    const whoosh = (t, dir) => {
      const src = ac.createBufferSource(),
        f = ac.createBiquadFilter(),
        g = ac.createGain(),
        pan = ac.createStereoPanner?.();
      src.buffer = noise();
      f.type = "bandpass";
      f.Q.value = 1.4;
      const [a, b] = dir > 0 ? [300, 5200] : [5200, 300];
      f.frequency.setValueAtTime(a, t);
      f.frequency.exponentialRampToValueAtTime(b, t + 0.42);
      src.connect(f);
      f.connect(g);
      if (pan) {
        pan.pan.setValueAtTime(-0.8 * dir, t);
        pan.pan.linearRampToValueAtTime(0.8 * dir, t + 0.45);
        g.connect(pan);
        pan.connect(out);
      } else g.connect(out);
      g.gain.setValueAtTime(0.0001, t);
      g.gain.exponentialRampToValueAtTime(0.115, t + 0.18);
      g.gain.exponentialRampToValueAtTime(0.0001, t + 0.5);
      src.start(t, Math.random() * 0.4);
      src.stop(t + 0.55);
      // sub drop for weight: starts silent with the envelope and swells in, so small speakers get no click
      const o = ac.createOscillator(),
        og = ac.createGain();
      o.type = "sine";
      o.frequency.setValueAtTime(dir > 0 ? 90 : 60, t + 0.12);
      o.frequency.exponentialRampToValueAtTime(dir > 0 ? 50 : 80, t + 0.5);
      o.connect(og);
      og.connect(out);
      env(og, t + 0.12, 0.06, 0.16, 0.36);
      o.start(t + 0.12);
      o.stop(t + 0.6);
    };
    const osc = (type, f0, t, dur, vol, { f1 = f0, dest = out, a = 0.005 } = {}) => {
      const o = ac.createOscillator(),
        g = ac.createGain();
      o.type = type;
      o.frequency.setValueAtTime(f0, t);
      if (f1 !== f0) o.frequency.exponentialRampToValueAtTime(f1, t + dur);
      o.connect(g);
      g.connect(dest);
      env(g, t, a, vol, dur);
      o.start(t);
      o.stop(t + a + dur + 0.05);
    };
    const bell = (m, t, vol = 0.08, dur = 1.6, dest = out) =>
      [
        [1, 1],
        [2.76, 0.4],
        [5.4, 0.18],
        [8.93, 0.08],
      ].forEach(([r, v]) => osc(sk.bell || "sine", hz(m + tr) * r, t, dur / r ** 0.4, vol * v, { dest }));
    const pan = (p, dest = out) => {
      const n = ac.createStereoPanner?.();
      if (!n) return dest;
      n.pan.value = p;
      n.connect(dest);
      return n;
    };
    const click = (t, f = 3000, vol = 0.12, q = 4, dest = out) => {
      const src = ac.createBufferSource(),
        bp = ac.createBiquadFilter(),
        g = ac.createGain();
      src.buffer = noise();
      bp.type = "bandpass";
      bp.frequency.value = f;
      bp.Q.value = q;
      src.connect(bp);
      bp.connect(g);
      g.connect(dest);
      env(g, t, 0.001, vol, 0.03);
      src.start(t, Math.random() * 0.5);
      src.stop(t + 0.05);
    };
    const pad = (ms, t, dur, vol = 0.05, type = "sawtooth", cut = 1800, dest = out) =>
      ms.forEach(m => {
        const f = ac.createBiquadFilter(),
          g = ac.createGain();
        f.type = "lowpass";
        f.frequency.setValueAtTime(300, t);
        f.frequency.linearRampToValueAtTime(cut, t + dur * 0.5);
        f.frequency.linearRampToValueAtTime(400, t + dur);
        [-9, 9].forEach(d => {
          const o = ac.createOscillator();
          o.type = sk.wave || type;
          o.frequency.value = hz(m + tr);
          o.detune.value = d * (sk.detune ?? 1);
          o.connect(f);
          o.start(t);
          o.stop(t + dur + 0.1);
        });
        f.connect(g);
        g.connect(dest);
        g.gain.setValueAtTime(0.0001, t);
        g.gain.exponentialRampToValueAtTime(vol, t + dur * 0.4);
        g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
      });
    // One declarative event (SynthEvent) at time base `t`: `note` may be a list, played together, or `every` seconds
    // apart; `pan` (-1..1) places it; `dry` skips the echo. Unset fields keep each voice's defaults.
    const VOICES = {
      tone: (e, m, t, dest) => tone(m, t, { type: e.type, dur: e.dur, vol: e.vol, cutoff: e.cutoff, detune: e.detune, dest }),
      bell: (e, m, t, dest) => bell(m, t, e.vol, e.dur, dest),
      osc: (e, m, t, dest) => osc(e.type || "sine", e.hz ?? hz(m), t, e.dur ?? 0.2, e.vol ?? 0.05, { f1: e.to ?? (e.toNote != null ? hz(e.toNote) : undefined), dest, a: e.attack }),
      click: (e, m, t, dest) => click(t, e.hz, e.vol, e.q, dest),
    };
    const schedule = (events, t0) => {
      for (const e of events) {
        const t = t0 + (e.at || 0),
          to = bus || (e.dry ? dry : out),
          dest = e.pan != null ? pan(e.pan, to) : to;
        if (e.voice === "pad") {
          pad([].concat(e.note), t, e.dur ?? 2, e.vol, e.type, e.cutoff, dest);
          continue;
        }
        const play = VOICES[e.voice];
        if (!play) throw new Error(`CracktroDeck.synth: unknown voice "${e.voice}"`);
        const notes = e.note == null ? [undefined] : [].concat(e.note);
        notes.forEach((m, i) => play(e, m, t + i * (e.every || 0), dest));
      }
    };
    const play = fn => {
      played++;
      if (muted || !init()) return;
      fn(ac.currentTime + 0.01);
    };
    // In-slide event sounds (pops, keys, pings) only play while the slide is fresh, so looping animations don't
    // repeat their melody forever. Entering a slide or stepping restarts the window.
    const CUE_WINDOW = 15;
    const cue = fn => {
      if (ac && ac.currentTime - cueSince > CUE_WINDOW) return;
      play(fn);
    };
    let muted = true;
    const kit = {
      get ac() {
        return ac;
      },
      get out() {
        return out;
      },
      get master() {
        return master;
      },
      get dry() {
        return dry;
      },
      get ui() {
        return ui;
      },
      get style() {
        return sk;
      },
      get muted() {
        return muted;
      },
      init,
      hz,
      env,
      noise,
      tone,
      bell,
      osc,
      click,
      pad,
      pan,
      whoosh,
      play,
      cue,
      schedule,
    };
    /** @type {CracktroDeck.SynthDef} */
    const spec = (typeof def === "function" ? def(kit) : def) || {};
    const key = storeKey(spec.storage || "aw-mute");
    // an embedded slide and the presenter window stay silent without touching the saved preference
    muted =
      EMBED ||
      PRESENTER ||
      (() => {
        try {
          const v = localStorage.getItem(key);
          return v == null ? !!spec.muted : v === "1";
        } catch {
          return !!spec.muted;
        }
      })();
    const run = (x, t, args) => (typeof x === "function" ? x(t, ...args) : schedule(x, t));
    const MUSIC = spec.music || {};
    // Filtered noise burst with its own decay: the raw material of mechanical clicks, rubs and ratchets.
    const rub = (t, f, vol, q, rel, type = "bandpass", f1 = f) => {
      const src = ac.createBufferSource(),
        bp = ac.createBiquadFilter(),
        g = ac.createGain();
      src.buffer = noise();
      bp.type = type;
      bp.frequency.setValueAtTime(f, t);
      if (f1 !== f) bp.frequency.exponentialRampToValueAtTime(f1, t + rel);
      bp.Q.value = q;
      src.connect(bp);
      bp.connect(g);
      g.connect(ui);
      env(g, t, 0.001, vol, rel);
      src.start(t, Math.random() * 0.5);
      src.stop(t + rel + 0.03);
    };
    const thump = (t, f0, f1, dur, vol) => osc("sine", f0, t, dur, vol, { f1, dest: ui, a: 0.001 });
    const jit = (n = 1) => 1 + (Math.random() - 0.5) * 0.12 * n;
    // Button feedback (sfx.ui(kind, opts)): subtle by default, a soft tick for a press and a short blip up or down for
    // a toggle turned on or off. Simulator controls (knobs.js) add hardware voices, each modelled on the real part:
    // a knob's crisp detent, a rotary selector's chunky ratchet, a fader's sliding rub (pitch follows its position
    // `opts.f`), a band thumb's lighter slide, a toggle switch's snap (`opts.on`), a push button's clack and an end
    // stop's dull thud. `opts.dir` (±1) tilts detents up or down. `spec.ui` replaces kinds (event lists or
    // (t, kind, opts) functions) or, false, drops them; events land on the echo-free ui bus, which outlives slide
    // changes and follows the skin's `ui` and `volume`.
    const UI =
      spec.ui === false
        ? null
        : {
            press: [{ voice: "click", hz: 2400, vol: 0.03, q: 5 }],
            on: t => (click(t, 2600, 0.025, 5, ui), osc(sk.wave || "triangle", 1320, t, 0.05, 0.012, { f1: 1760, dest: ui })),
            off: t => (click(t, 1800, 0.025, 5, ui), osc(sk.wave || "triangle", 1320, t, 0.05, 0.012, { f1: 990, dest: ui })),
            knob: (t, _k, o = {}) => {
              rub(t, (o.dir < 0 ? 3000 : 3600) * jit(), 0.05, 7, 0.012);
              thump(t, 160 * jit(), 90, 0.02, 0.025);
            },
            dial: (t, _k, o = {}) => {
              rub(t, 1300 * jit(), 0.07, 3, 0.02);
              rub(t + 0.011, (o.dir < 0 ? 2200 : 2700) * jit(), 0.035, 6, 0.012);
              thump(t, 120 * jit(), 65, 0.05, 0.045);
            },
            fader: (t, _k, o = {}) => {
              const f = 500 + 2200 * Math.max(0, Math.min(1, o.f ?? 0.5));
              rub(t, f * jit(), 0.03, 1.4, 0.045, "bandpass", f * (o.dir < 0 ? 0.85 : 1.15));
              rub(t, 5200 * jit(2), 0.008, 2, 0.01, "highpass");
            },
            band: (t, _k, o = {}) => {
              const f = 800 + 2600 * Math.max(0, Math.min(1, o.f ?? 0.5));
              rub(t, f * jit(), 0.02, 2, 0.03);
            },
            switch: (t, _k, o = {}) => {
              rub(t, 4800 * jit(), 0.08, 9, 0.008);
              rub(t + 0.006, o.on === false ? 900 : 1300, 0.05, 2.5, 0.025);
              thump(t + 0.004, o.on === false ? 140 : 190, 80, 0.04, 0.04);
            },
            button: (t, _k, o = {}) => {
              rub(t, 2100 * jit(), 0.05, 4, 0.014);
              thump(t, 230, 120, 0.03, 0.03);
              if (o.up !== false) rub(t + 0.07, 2900 * jit(), 0.02, 5, 0.01);
            },
            stop: t => {
              thump(t, 95, 50, 0.09, 0.06);
              rub(t, 650, 0.03, 1.5, 0.03, "lowpass");
            },
            ...(spec.ui || {}),
          };
    // Built-in Berlin techno bed, driven by a slide's `techno` level: 4/4 kick, off-beat hats, acid line, claps and
    // stabs. k in (0..1] sets both tempo (128 → 146 BPM) and how many layers are in; 0 fades it out. It plays on `dry`
    // and the persistent `master`, so it rolls across slide changes until a slide without `techno` stops it. A skin
    // with `music: false` keeps it silent; `extend` may replace it.
    const TZ = { k: 0, timer: null, next: 0, i: 0, bus: null, send: null };
    const ACID = [36, 36, 48, 36, 39, 36, 43, 46, 36, 36, 48, 51, 36, 39, 43, 36];
    const ACC = [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0];
    const tnoise = (t, dur, vol, type, f, q = 1, dest = TZ.bus) => {
      const src = ac.createBufferSource(),
        bf = ac.createBiquadFilter(),
        g = ac.createGain();
      src.buffer = noise();
      bf.type = type;
      bf.frequency.value = f;
      bf.Q.value = q;
      src.connect(bf);
      bf.connect(g);
      g.connect(dest);
      env(g, t, 0.001, vol, dur);
      src.start(t, Math.random() * 0.5);
      src.stop(t + dur + 0.05);
    };
    const kick = t => {
      const o = ac.createOscillator(),
        g = ac.createGain();
      o.type = "sine";
      o.frequency.setValueAtTime(160, t);
      o.frequency.exponentialRampToValueAtTime(48, t + 0.11);
      o.connect(g);
      g.connect(TZ.bus);
      env(g, t, 0.002, 0.95, 0.32);
      o.start(t);
      o.stop(t + 0.4);
      tnoise(t, 0.012, 0.25, "highpass", 3000);
    };
    const acid = (m, t, dur, cutoff, acc) => {
      const o = ac.createOscillator(),
        bf = ac.createBiquadFilter(),
        g = ac.createGain();
      o.type = "sawtooth";
      o.frequency.value = hz(m);
      bf.type = "lowpass";
      bf.Q.value = acc ? 18 : 11;
      bf.frequency.setValueAtTime(cutoff * (acc ? 1.8 : 1), t);
      bf.frequency.exponentialRampToValueAtTime(140, t + dur);
      o.connect(bf);
      bf.connect(g);
      g.connect(TZ.bus);
      env(g, t, 0.003, acc ? 0.16 : 0.1, dur);
      o.start(t);
      o.stop(t + dur + 0.05);
    };
    const stab = t =>
      [60, 63, 67, 70].forEach(m => {
        const o = ac.createOscillator(),
          bf = ac.createBiquadFilter(),
          g = ac.createGain();
        o.type = "sawtooth";
        o.frequency.value = hz(m);
        o.detune.value = (Math.random() - 0.5) * 16;
        bf.type = "lowpass";
        bf.frequency.setValueAtTime(3200, t);
        bf.frequency.exponentialRampToValueAtTime(500, t + 0.18);
        o.connect(bf);
        bf.connect(g);
        g.connect(TZ.send);
        env(g, t, 0.003, 0.035, 0.18);
        o.start(t);
        o.stop(t + 0.25);
      });
    const tsched = () => {
      while (TZ.next < ac.currentTime + 0.12) {
        const k = TZ.k,
          s16 = 60 / (128 + 18 * k) / 4,
          t = TZ.next,
          i = TZ.i % 16,
          bar = (TZ.i / 16) | 0;
        if (i % 4 === 0) kick(t);
        if (i % 4 === 2) tnoise(t, 0.11, 0.11, "highpass", 8000);
        if (k > 0.25 && (i === 4 || i === 12)) [0, 0.011, 0.022].forEach(d => tnoise(t + d, d === 0.022 ? 0.14 : 0.02, 0.18, "bandpass", 1500, 1.2));
        if (k > 0.45 && i % 4 !== 2) tnoise(t, 0.03, 0.035 + (i % 2 ? 0 : 0.02), "highpass", 9500);
        acid(ACID[i] + (bar % 4 === 3 ? 5 : 0), t, s16 * 0.9, 300 + 2600 * k * (0.6 + 0.4 * Math.sin(TZ.i / 24)), ACC[i]);
        if (k > 0.7 && (i === 3 || i === 10)) stab(t);
        if (k > 0.85 && i === 14 && bar % 2) tnoise(t, s16 * 2, 0.06, "bandpass", 600 + 400 * Math.random(), 3);
        TZ.next += s16;
        TZ.i++;
      }
    };
    const techno = level => {
      let k = Math.min(1, Math.max(0, +level || 0));
      if (muted || sk.music === false || (k > 0 && !init())) k = 0;
      TZ.k = k;
      if (k > 0 && !TZ.timer) {
        const t = ac.currentTime;
        TZ.bus = ac.createGain();
        TZ.bus.gain.setValueAtTime(0.0001, t);
        TZ.bus.gain.exponentialRampToValueAtTime(1, t + 0.4);
        TZ.bus.connect(dry);
        TZ.send = ac.createGain();
        TZ.send.gain.value = 1;
        TZ.send.connect(TZ.bus);
        TZ.send.connect(master);
        TZ.next = t + 0.05;
        TZ.i = 0;
        TZ.timer = setInterval(tsched, 25);
        tsched();
      } else if (k <= 0 && TZ.timer) {
        clearInterval(TZ.timer);
        TZ.timer = null;
        const b = TZ.bus,
          s = TZ.send,
          t = ac.currentTime;
        b.gain.cancelScheduledValues(t);
        b.gain.setValueAtTime(b.gain.value, t);
        b.gain.exponentialRampToValueAtTime(0.0001, t + 0.35);
        setTimeout(() => {
          b.disconnect();
          s.disconnect();
        }, 600);
      }
    };
    const api = {
      unlock: init,
      cut,
      // a presenter step inside a slide restarts the in-slide sound window
      touch: () => ac && (cueSince = ac.currentTime),
      techno,
      // a slide change: the whoosh, then the band's music shifted by `shift` semitones. The skin may transpose it,
      // swap in one theme for every band (`music: "<name>"`) or drop it (`music: false`).
      slide: (dir, music, shift = 0) =>
        play(t => {
          if (spec.whoosh !== false) whoosh(t, dir);
          if (sk.music === false) return;
          tr = shift + (sk.transpose || 0);
          try {
            const m = MUSIC[typeof sk.music === "string" && MUSIC[sk.music] ? sk.music : music];
            if (m) run(m, t, []);
          } finally {
            tr = 0;
          }
        }),
      step: (dir = 1) =>
        play(t => {
          const m = 72 + SCALE[(Math.random() * 6) | 0];
          tone(dir > 0 ? m : m - 5, t, { type: "square", dur: 0.18, vol: 0.06, cutoff: 4200, detune: 4 });
          tone(dir > 0 ? m + 12 : m - 17, t + 0.06, { type: "triangle", dur: 0.25, vol: 0.05, cutoff: 5000, detune: 2 });
        }),
      ui(kind = "press", opts = {}) {
        const body = UI && (UI[kind] || UI.press);
        if (!body || sk.ui === 0 || sk.ui === false) return;
        play(t => {
          bus = ui;
          try {
            run(body, t, [kind, opts || {}]);
          } finally {
            bus = null;
          }
        });
      },
      // the break timer's sounds on the dry bus (no echo, outlives slide changes, past the in-slide cue window): a
      // tick-tock `at` seconds ahead, brighter over the last ten seconds, and a rising bell chime at zero
      clock:
        spec.clock === false
          ? undefined
          : {
              tick: (n = 0, at = 0) =>
                play(t => {
                  const s = t + Math.max(0, +at || 0),
                    hi = n % 2 === 1,
                    last = n > 0 && n <= 10;
                  click(s, hi ? 3200 : 2400, last ? 0.11 : 0.08, 8, dry);
                  osc("sine", (hi ? 1760 : 1320) * (last ? 1.5 : 1), s, 0.03, last ? 0.03 : 0.018, { dest: dry, a: 0.001 });
                }),
              ring: () => play(t => [84, 88, 91, 96].forEach((m, i) => bell(m, t + i * 0.16, 0.09, 1.8, dry))),
            },
      // how many sounds were requested; create() compares it around a click to avoid doubling feedback
      get played() {
        return played;
      },
      // runtime skin hook (CracktroDeck create `skins[*].sound`): restyles voices, music and mix live
      theme(o) {
        sk = o || {};
        mix();
        if (sk.music === false) this.techno(0);
      },
      toggle() {
        muted = !muted;
        if (muted) this.techno(0);
        try {
          localStorage.setItem(key, muted ? "1" : "0");
        } catch {}
        if (!muted) this.step();
        return muted;
      },
      get muted() {
        return muted;
      },
    };
    // Named sounds become methods: an event list or { events | play(t, ...args), gap, always }. `gap` drops repeats
    // closer than that many seconds; `always` plays past the in-slide cue window (timers, alarms).
    for (const [name, s] of Object.entries(spec.sounds || {})) {
      /** @type {{ events?: CracktroDeck.SynthEvent[], play?: (t: number, ...args: any[]) => void, gap?: number, always?: boolean }} */
      const o = Array.isArray(s) || typeof s === "function" ? { play: /** @type {any} */ (s) } : s,
        body = o.play || o.events,
        gap = o.gap || 0;
      let last = -Infinity;
      api[name] = (...args) =>
        (o.always ? play : cue)(t => {
          if (gap && t - last < gap) return;
          last = t;
          run(body, t, args);
        });
    }
    Object.assign(api, spec.extend?.(kit, api) || {});
    return api;
  };

  // ---------- motion ----------
  // Animations off (Q, a link's motion=0, controller.motion) makes the deck behave as under the OS "reduce motion"
  // setting: every `prefers-reduced-motion: reduce` media rule applies, reducedMotion() is true for slide code, and
  // CSS animations and transitions finish at once. A link's motion param, then the viewer's last pick, set it at load.
  const MOTION_KEY = storeKey("aw-motion");
  const SCHEME_KEY = storeKey("aw-scheme");
  const RM_TEST = /\(\s*prefers-reduced-motion\s*:\s*reduce\s*\)/i;
  const RM_ALL = new RegExp(RM_TEST.source, "gi");
  const osReduced = matchMedia("(prefers-reduced-motion: reduce)");
  const motionParam = () => {
    const pairs = location.hash
      .slice(1)
      .split("&")
      .filter(p => p.includes("="))
      .join("&");
    return new URLSearchParams(pairs).get("motion") ?? new URLSearchParams(location.search).get("motion");
  };
  let motionOff = (() => {
    const p = motionParam();
    if (p != null) return /^(0|off|false|no)$/i.test(p);
    try {
      return localStorage.getItem(MOTION_KEY) === "off";
    } catch {
      return false;
    }
  })();
  const reducedMotion = () => motionOff || osReduced.matches;
  // The current slide's clock: performance.now() minus the time it spent parked off screen (a tour left by a jump and
  // resumed with B), so its timed steps continue from where they stopped. tick(t) gets the same clock.
  let clockOff = 0;
  // diagnose.js pins the clock to seek timed and tick-driven slides deterministically; null in normal presentation.
  /** @type {number | null} */
  let clockPin = null;
  const now = () => clockPin ?? performance.now() - clockOff;
  const motionSubs = new Set();
  osReduced.addEventListener?.("change", () => motionSubs.forEach(f => f()));
  // Keep original media text so motion and explicit desktop viewport overrides can be combined safely.
  const rmText = new WeakMap();
  const paintMotionCss = () => {
    const walk = rules => {
      for (const r of rules) {
        if (r instanceof CSSMediaRule) {
          let orig = rmText.get(r);
          if (orig == null && (DESKTOP_VIEWPORT || RM_TEST.test(r.media.mediaText))) rmText.set(r, (orig = r.media.mediaText));
          if (orig != null) {
            const motion = motionOff ? orig.replace(RM_ALL, "(min-width: 0px)") : orig;
            const want = DESKTOP_VIEWPORT ? desktopMedia(motion, DESKTOP_VIEWPORT) : motion;
            if (r.media.mediaText !== want) r.media.mediaText = want;
          }
        }
        if (r.cssRules) walk(r.cssRules);
      }
    };
    for (const sheet of document.styleSheets) {
      let rules;
      try {
        rules = sheet.cssRules;
      } catch {
        continue;
      }
      walk(rules);
    }
    document.documentElement.classList.toggle("motion-off", motionOff);
  };
  // style sheets added later (the deck's CSS, a lazily opened dialog) follow the current setting
  new MutationObserver(() => (motionOff || DESKTOP_VIEWPORT) && paintMotionCss()).observe(document.head, { childList: true, subtree: true });
  const setMotionOff = off => {
    motionOff = !!off;
    paintMotionCss();
    motionSubs.forEach(f => f());
  };
  if (motionOff) paintMotionCss();

  // ---------- runtime styles ----------
  const runtimeCss = (W, H) => chromeSelector(`
    .cr-live { position: absolute; width: 1px; height: 1px; overflow: hidden; clip-path: inset(50%); white-space: nowrap; }
    .cr-reveal-item { transition: opacity .3s ease, transform .3s ease, outline-color .3s ease; }
    .cr-reveal-item.cr-reveal-future { opacity: .16; transform: translateY(8px); }
    .cr-reveal-item.cr-reveal-previous { opacity: 1; transform: none; }
    .cr-reveal-item.cr-reveal-current { opacity: 1; transform: translateY(-4px); outline: 2px solid var(--ac, #79c0ff); outline-offset: 4px; }
    @media (prefers-reduced-motion: reduce) { html .cr-reveal-item.cr-reveal-item { transition: none !important; transform: none; } }
    :where(.cr-still, .cr-still *, .cr-still *::before, .cr-still *::after) { transition-duration: 0s !important; transition-delay: 0s !important; animation-duration: 0s !important; animation-delay: 0s !important; }
    :where(.cr-head) { display: grid; gap: 18px; align-content: start; }
    :where(.cr-head > h2) { margin: 0; }
    :where(.cr-lede) { margin: 0; max-width: 1380px; font-size: 34px; color: #c9d1d9; }
    :where(.cr-card) { background: #151b23e0; border: 1px solid #30363d; border-radius: 22px; padding: 28px 34px; display: grid; gap: 14px; align-content: start; }
    :where(.cr-card > h3) { margin: 0; font: 700 34px/1.2 var(--display); font-variation-settings: "wght" 700, "wdth" var(--wdth); color: #f0f6fc; }
    :where(.cr-card p) { margin: 0; color: #c9d1d9; font-size: 28px; line-height: 1.4; }
    :where(.cr-card-label) { font: 500 20px/1 var(--mono); letter-spacing: .1em; text-transform: uppercase; color: var(--ac, #79c0ff); }
    :where(.cr-keys) { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; }
    :where(.cr-kbd) { display: inline-block; min-width: 1.6em; padding: 3px 12px 2px; border: 1px solid #3d444d; border-bottom-width: 4px; border-radius: 10px;
      background: #0d1117; color: #f0f6fc; font: 500 24px/1.3 var(--mono); text-align: center; }
    /* ANSI highlighting (ansi): GitHub dark terminal palette; --cr-ansi-0..15 retune the 16 colours */
    :where(:root, .cr-ansi) { --cr-ansi-0: #484f58; --cr-ansi-1: #ff7b72; --cr-ansi-2: #3fb950; --cr-ansi-3: #d29922; --cr-ansi-4: #58a6ff; --cr-ansi-5: #bc8cff;
      --cr-ansi-6: #39c5cf; --cr-ansi-7: #b1bac4; --cr-ansi-8: #6e7681; --cr-ansi-9: #ffa198; --cr-ansi-10: #56d364; --cr-ansi-11: #e3b341; --cr-ansi-12: #79c0ff;
      --cr-ansi-13: #d2a8ff; --cr-ansi-14: #56d4dd; --cr-ansi-15: #f0f6fc; --cr-ansi-fgd: #e6edf3; --cr-ansi-bgd: #0d1117; }
    /* a dark terminal panel in every band: color-scheme keeps derived light-dark() colours on their dark value */
    :where(.cr-ansi) { color-scheme: dark; margin: 0; padding: 18px 0; border: 1px solid #3d444d; border-radius: 14px; background: var(--cr-ansi-bgd); color: var(--cr-ansi-fgd);
      font: 500 24px/1.5 var(--mono); tab-size: 2; overflow-x: auto; text-align: start; }
    :where(.cr-ansi-l) { display: block; padding: 0 1.4ch; white-space: pre; border-left: 6px solid transparent; }
    :where(mark.cr-ansi-l) { background: #4493f829; border-left-color: #4493f8; color: inherit; }
    :where(.cr-ansi-n) { display: inline-block; min-width: 3ch; margin-right: 1.5ch; text-align: right; color: #6e7681; user-select: none; }
    :where(.cr-ansi-fg) { color: var(--f); }
    :where(.cr-ansi-bg) { background: var(--b); }
    :where(.cr-ansi-b) { font-weight: 700; }
    :where(.cr-ansi-d) { opacity: .6; }
    :where(.cr-ansi-i) { font-style: italic; }
    :where(.cr-ansi-u) { text-decoration: underline; }
    :where(.cr-ansi-s) { text-decoration: line-through; }
    :where(.cr-ansi-u.cr-ansi-s) { text-decoration: underline line-through; }
  /* safe-area insets (notch, home indicator) are 0 unless the page is drawn edge to edge (viewport-fit=cover) */
  :root { --mono: ui-monospace, Menlo, monospace; --sb: env(safe-area-inset-bottom, 0px); --sl: env(safe-area-inset-left, 0px); --sr: env(safe-area-inset-right, 0px); }
  /* chrome tokens for dark bands (body.light keeps its own greys); a skin's tokens override them inline on <html> */
  /* type tokens: config.type / skin.type override them (see typeCss); --display falls back to the body family */
  :root { --sans: "Mona Sans", -apple-system, "Segoe UI", sans-serif; --display: var(--sans); --wdth: 100; }
  /* slide headings only (zero specificity): dialogs and other chrome keep their own faces */
  :where(.stage) :where(h1, h2, h3, .ch) { font-family: var(--display); }
  :root { --ui-accent: #3fb950; --ui-bg: #151b23cc; --ui-line: #3d444d; --ui-fg: #9198a1; --ui-hi: #f0f6fc; --ui-dot: #ffffff40; }
  *, *::before, *::after { box-sizing: border-box; }
  /* Keep the arrow over deck content, controls, and overlays. */
  *, *::before, *::after, *::backdrop { cursor: default !important; }
  html, body { margin: 0; height: 100%; overflow: hidden; overscroll-behavior: none; background: #0d1117; color: #f0f6fc;
    font-family: var(--sans); -webkit-font-smoothing: antialiased; }
  /* light mode (data-scheme: scheme "light", scheme "auto" under prefers-color-scheme: light, or a skin's scheme "light") */
  html[data-scheme="light"], html[data-scheme="light"] body { background: #f6f8fa; color-scheme: light; }
  html[data-scheme="dark"] { color-scheme: dark; }
  html[data-scheme="light"] body.light { color: #1f2328; }
  /* slides resolve light-dark(light, dark) by their band */
  .stage { color-scheme: dark; }
  body.light .stage { color-scheme: light; }
  html.cracktro-reading, body.cracktro-reading { height: auto; min-height: 100%; overflow: visible; overscroll-behavior: auto; }
  body.cracktro-reading > .cracktro-stage-only, .cracktro-reader[hidden] { display: none !important; }
  .cracktro-reader {
    --read-bg: #fff; --read-fg: #161616; color-scheme: light;
    min-block-size: 100vh; background: var(--read-bg); color: var(--read-fg);
    font: 400 1.25rem/1.5 system-ui, sans-serif; overflow-wrap: anywhere;
    padding: 1rem max(1rem, env(safe-area-inset-right)) 2rem max(1rem, env(safe-area-inset-left));
  }
  .cracktro-reader[data-palette="dark"] { --read-bg: #111; --read-fg: #fafafa; color-scheme: dark; }
  .cracktro-reader > * { max-inline-size: 65ch; margin-inline: auto; }
  .cracktro-reader h1 { font: 700 1.75em/1.2 system-ui, sans-serif; margin-block: .35em; }
  .cracktro-read-controls { display: flex; flex-wrap: wrap; gap: .75rem; align-items: center; }
  .cracktro-reader :is(button, select) {
    font: inherit; color: inherit; background: var(--read-bg); border: 2px solid currentColor;
    border-radius: .25rem; min-block-size: 2.75rem; padding: .25em .5em; max-inline-size: 100%;
  }
  .cracktro-reader label { display: grid; grid-template-columns: minmax(0, 1fr); gap: .25rem; min-inline-size: 0; max-inline-size: 100%; }
  .cracktro-reader button:disabled { opacity: .6; }
  .cracktro-reader :focus-visible, .ct-a11y :focus-visible, :is(.ct-a11y-launch, .smp-a11y, .smb):focus-visible { outline: 3px solid currentColor; outline-offset: 3px; }
  .ct-a11y-launch, .ct-a11y button {
    min-block-size: 44px; padding: .35em .65em; border: 2px solid currentColor; border-radius: 6px;
    background: #0d1117; color: #f0f6fc; font: 700 1rem/1.3 system-ui, sans-serif; text-align: start;
  }
  .ct-a11y-launch {
    position: fixed; top: max(12px, env(safe-area-inset-top)); left: calc(12px + var(--sl));
    max-inline-size: calc(100% - 24px - var(--sl) - var(--sr)); z-index: 6;
  }
  .ct-a11y-launch:not(:focus) { clip-path: inset(50%); pointer-events: none; }
  body:is(.kiosk, .lobby, .rec) .ct-a11y-launch { display: none; }
  .ct-a11y {
    inline-size: min(24rem, calc(100% - 24px - var(--sl) - var(--sr))); max-block-size: calc(100% - 24px);
    padding: 1rem; background: #0d1117; color: #f0f6fc; border: 2px solid currentColor; border-radius: 8px;
    font: 400 1rem/1.5 system-ui, sans-serif; overflow-wrap: anywhere;
  }
  .ct-a11y::backdrop { background: #010409aa; }
  .ct-a11y h2 { margin: 0 0 .75rem; font-size: 1.4em; }
  .ct-a11y button { display: block; inline-size: 100%; margin-block-start: .75rem; }
  .ct-a11y label { display: block; margin-block: 1rem .5rem; }
  .ct-a11y select { inline-size: 100%; padding: .5rem; font: inherit; color: inherit; background: #151b23; border: 1px solid #9198a1; border-radius: .25rem; }
  .ct-a11y p { font-size: .9em; line-height: 1.5; }
  .ct-a11y :is(button:hover, button[aria-pressed="true"]) { background: #30363d; }
  .ct-a11y-state { margin-inline-start: .5em; padding: .1em .3em; border: 1px solid; border-radius: .25em; }
  .cracktro-reader pre { white-space: pre-wrap; overflow-wrap: anywhere; padding: .75em; border: 1px solid; }
  /* ANSI colours an agent wrote into a code block, tuned for the light reading palette */
  .cracktro-reader:not([data-palette="dark"]) { --cr-ansi-0: #24292f; --cr-ansi-1: #cf222e; --cr-ansi-2: #116329; --cr-ansi-3: #4d2d00; --cr-ansi-4: #0969da;
    --cr-ansi-5: #8250df; --cr-ansi-6: #1b7c83; --cr-ansi-7: #57606a; --cr-ansi-8: #57606a; --cr-ansi-9: #a40e26; --cr-ansi-10: #1a7f37; --cr-ansi-11: #633c01;
    --cr-ansi-12: #0550ae; --cr-ansi-13: #6639ba; --cr-ansi-14: #1b7c83; --cr-ansi-15: #24292f; --cr-ansi-fgd: var(--read-fg); --cr-ansi-bgd: var(--read-bg); }
  .cracktro-reader[data-palette="dark"] { --cr-ansi-fgd: var(--read-fg); --cr-ansi-bgd: var(--read-bg); }
  .cracktro-reader table { table-layout: fixed; inline-size: 100%; border-collapse: collapse; }
  .cracktro-reader caption { text-align: start; font-weight: 700; }
  .cracktro-reader :is(th, td) { border: 1px solid; padding: .25em; text-align: start; vertical-align: top; }
  @media (forced-colors: active) {
    .cracktro-reader, .cracktro-reader[data-palette="dark"] { --read-bg: Canvas; --read-fg: CanvasText; }
    .cracktro-reader :focus-visible, .ct-a11y :focus-visible, :is(.ct-a11y-launch, .smp-a11y, .smb):focus-visible { outline-color: Highlight; }
  }
  canvas.bg { position: fixed; inset: 0; width: 100vw; height: 100vh; }
  .stage { position: absolute; left: 50%; top: 50%; width: ${W}px; height: ${H}px; transform-origin: 0 0; }
  .slide { position: absolute; inset: 0; visibility: hidden; pointer-events: none; }
  .cr-locked-slide { display: grid; place-items: center; padding: 9%; text-align: center; }
  .cr-lock-card { box-sizing: border-box; width: min(100%, ${W * 0.68}px); padding: ${W * 0.026}px; border: 2px solid currentColor;
    border-radius: 18px; color: light-dark(#1f2328, #f0f6fc); background: light-dark(#fff, #161b22); font-size: ${W * 0.023}px; }
  .cr-lock-card > svg { width: 2em; height: 2em; }
  .cr-lock-card h2 { font-size: 1.65em; margin: .15em 0; }
  .cr-lock-card p { margin: .5em 0; }
  .cr-lock-action { font: inherit; padding: .3em .75em; border: 2px solid currentColor; border-radius: .35em;
    color: inherit; background: transparent; cursor: pointer; }
  /* siblings in a group: reveal-style horizontal push; --dx is +100% going forward, -100% going back, 0 on first load.
     crossing groups: vertical push, up going forward and down going back (same duration and easing) */
  .slide.active { visibility: visible; pointer-events: auto; animation: slide-in .8s cubic-bezier(.26,.86,.44,.985) both; }
  .slide.leaving { visibility: visible; animation: slide-out .8s cubic-bezier(.26,.86,.44,.985) both; }
  /* a slide left at a later step keeps children that set visibility: visible themselves; clip them out */
  .slide:not(.active):not(.leaving) { clip-path: inset(50%); }
  /* hidden slides stay in the DOM: pause their (often infinite) animations so off-screen loops cost no frames until shown */
  .slide:not(.active):not(.leaving) *, .slide:not(.active):not(.leaving) *::before, .slide:not(.active):not(.leaving) *::after { animation-play-state: paused !important; }
  @keyframes slide-in { from { transform: translateX(var(--dx, 100%)); } to { transform: none; } }
  @keyframes slide-out { to { transform: translateX(calc(-1 * var(--dx, 100%))); } }
  .slide.active.up-in { animation: up-in .8s cubic-bezier(.26,.86,.44,.985) both; }
  .slide.leaving.up-out { animation: up-out .8s cubic-bezier(.26,.86,.44,.985) both; }
  .slide.active.down-in { animation: down-in .8s cubic-bezier(.26,.86,.44,.985) both; }
  .slide.fadeout { opacity: 0; transition: opacity .6s ease-in-out; }
  .slide.leaving.down-out { animation: down-out .8s cubic-bezier(.26,.86,.44,.985) both; }
  /* full-screen wash for bands whose theme sets red (red by default, recoloured by the theme's wash): fades over the
     previous slide, then sits behind the stage */
  .wash { position: fixed; inset: 0; pointer-events: none; opacity: 0; transition: opacity .9s ease-in-out;
    background: radial-gradient(ellipse 80% 75% at 50% 55%, var(--wash-1, #4a070c) 0%, var(--wash-2, #270306) 55%, var(--wash-3, #0c0102) 100%); }
  /* blueprint grid on its own layer above the wash, so it stays visible (and turns with the band theme) over the red */
  canvas.gridc { position: fixed; inset: 0; width: 100vw; height: 100vh; pointer-events: none; }
  .wash.cover + canvas.gridc { z-index: 4; }
  .wash.on { opacity: 1; }
  /* browser print (Ctrl/Cmd+P, Save as PDF): the current slide on one stage-sized page, unscaled, colours kept;
     Share > PDF exports every slide; the reader keeps the browser's paper. The stage sits at the page origin, since
     print fragments its untransformed box, and clips its overflow, which would otherwise shrink the page to fit. */
  @page cracktro-slide { size: ${W}px ${H}px; margin: 0; }
  @media print {
    :root, *, *::before, *::after { -webkit-print-color-adjust: exact !important; print-color-adjust: exact !important; }
    html:not(.cracktro-reading), body:not(.cracktro-reading) { width: ${W}px; height: ${H}px; overflow: hidden; page: cracktro-slide; }
    body:not(.cracktro-reading) > :not(canvas.bg, .wash, canvas.gridc, .stage) { display: none !important; }
    body:not(.cracktro-reading) > .stage { left: 0; top: 0; transform: none !important; transition: none !important; overflow: clip; }
  }
  .wash::after { content: ""; position: absolute; inset: 0;
    background: radial-gradient(ellipse 55% 60% at 50% 58%, transparent 30%, var(--wash-4, #1c0204b0) 70%, var(--wash-5, #050000f0) 100%); }
  .wash.on::after { animation: omen 7s ease-in-out infinite; }
  .wash.cover { z-index: 4; }
  @keyframes up-in { from { transform: translateY(100%); } to { transform: none; } }
  @keyframes up-out { to { transform: translateY(-100%); } }
  @keyframes down-in { from { transform: translateY(-100%); } to { transform: none; } }
  @keyframes down-out { to { transform: translateY(100%); } }
  .kicker { font: 500 24px/1 var(--mono); letter-spacing: .12em; text-transform: uppercase; color: #9198a1; font-stretch: 100%; }
  .active .kicker { animation: rise .9s cubic-bezier(.2,.9,.2,1) both .1s; }
  .ch { display: inline-block; font-variation-settings: "wght" 700, "wdth" var(--wdth); }
  .l-grad .ch { color: transparent; -webkit-background-clip: text; background-clip: text;
    background-image: linear-gradient(90deg, #f0f6fc, var(--lg, #f0f6fc), #f0f6fc, var(--lg, #f0f6fc), #f0f6fc);
    background-size: 1800px 100%; background-position: var(--bx) 0;
    padding-bottom: .14em; margin-bottom: -.14em; }
  @keyframes settle { from { opacity: 0; transform: translateY(.25em); filter: blur(4px); } to { opacity: 1; transform: none; filter: none; } }
  @keyframes breathe { 0%, 100% { font-variation-settings: "wght" 700, "wdth" var(--wdth); } 50% { font-variation-settings: "wght" 700, "wdth" var(--wdth); } }
  .l-out .ch { color: transparent; -webkit-text-stroke: 3px #f0f6fc; }
  @keyframes rise { from { opacity: 0; transform: translateY(.3em) scale(.94); filter: blur(6px); } to { opacity: 1; transform: none; filter: none; } }
  @keyframes flex { 0%, 100% { font-variation-settings: "wght" 700, "wdth" var(--wdth); } 50% { font-variation-settings: "wght" 700, "wdth" var(--wdth); } }
  @keyframes hue { from { background-position: var(--bx) 0; } to { background-position: calc(var(--bx) - 1800px) 0; } }
  body.light .kicker { color: #424a53; }
  body.light .l-grad .ch { background-image: linear-gradient(90deg, #1f2328, var(--lg, #1f2328), #1f2328, var(--lg, #1f2328), #1f2328); }
  body.light .l-out .ch { -webkit-text-stroke-color: #1f2328; }
  body.light .dots button { background: #1f232833; }
  body.light .dots button.hd { background: transparent; box-shadow: inset 0 0 0 2px #1f232859; }
  body.light .dots button.on { background: #1f2328; box-shadow: none; }
  body.light .snd, body.light .fzb, body.light .smb, body.light .ntb, body.light .ksb, body.light .ccb, body.light .vcb, body.light .wzb, body.light .shb, body.light .cr-dock-action, body.light .arrows button { border-color: #9ea7b3; background: #e6eaefcc; color: #424a53; }
  body.light .snd:hover, body.light .fzb:hover, body.light .smb:hover, body.light .ntb:hover, body.light .ksb:hover, body.light .ccb:hover, body.light .vcb:hover, body.light .wzb:hover, body.light .shb:hover, body.light .cr-dock-action:hover, body.light .arrows button:hover { color: #1f2328; border-color: #818b98; }
  /* research prototype badge on every gh cao slide (top right, clear of the chrome) */
  .proto { position: absolute; right: 110px; top: 76px; display: flex; align-items: center; gap: 14px; padding: 12px 22px; border: 2px dashed #e3b341; border-radius: 999px; background: #0d1117cc; font: 600 20px/1 var(--mono); letter-spacing: .12em; text-transform: uppercase; color: #e3b341; z-index: 5; }
  .proto i { width: 12px; height: 12px; border-radius: 50%; background: #e3b341; box-shadow: 0 0 12px #e3b341; animation: proto-blink 1.6s ease-in-out infinite; }
  .proto span { color: #56d4dd; letter-spacing: .04em; text-transform: none; padding-left: 14px; border-left: 1px solid #3d444d; }
  @keyframes proto-blink { 50% { opacity: .25; } }
  .bh .proto { top: 96px; right: 140px; }
  /* experimental badge on every slide that sets experimental (same spot as .proto) */
  .xbadge { position: absolute; right: 110px; top: 76px; display: flex; align-items: center; gap: 12px; padding: 12px 22px; border: 2px solid #f0883e; border-radius: 999px; background: #0d1117cc; font: 600 18px/1 var(--mono); letter-spacing: .12em; text-transform: uppercase; color: #f0883e; z-index: 5; }
  .xbadge span { color: #9198a1; letter-spacing: .04em; text-transform: none; padding-left: 12px; border-left: 1px solid #3d444d; }
  /* --- chrome --- */
  .progress { position: fixed; left: 0; bottom: 0; height: 5px; width: 100%; transform-origin: 0 50%;
    background: var(--ui-accent); transition: transform .8s cubic-bezier(.7,0,.2,1); z-index: 5; }
  /* skin toast (T): names the look for a moment after a switch */
  .skt { position: fixed; left: 50%; top: 18px; transform: translate(-50%, -8px); display: flex; align-items: baseline; gap: 10px; padding: 9px 16px; border: 1px solid var(--ui-line); border-radius: 999px;
    background: var(--ui-bg); color: var(--ui-hi); font: 600 14px/1 var(--mono); letter-spacing: .04em; opacity: 0; pointer-events: none; z-index: 7; transition: opacity .3s, transform .3s; }
  .skt.on { opacity: 1; transform: translate(-50%, 0); }
  .skt small { color: var(--ui-fg); font: 400 13px/1 var(--mono); letter-spacing: 0; }
  body.light .skt { border-color: #9ea7b3; background: #e6eaefee; color: #1f2328; }
  body.light .skt small { color: #424a53; }
  @media (prefers-reduced-motion: reduce) { .skt { transition: none; } }
  /* dot map: one row per band, header dot outlined; the band you are in is bright, others dim until hovered */
  .dots { position: fixed; left: calc(28px + var(--sl)); bottom: calc(22px + var(--sb)); display: flex; flex-direction: column; gap: 5px; z-index: 5; opacity: .25; transition: opacity .3s; }
  .dots:hover, .dots:focus-within { opacity: 1; }
  .dots .drow { display: flex; gap: 5px; opacity: .45; transition: opacity .3s; }
  .dots .drow.on, .dots:hover .drow { opacity: 1; }
  .dots button { width: 8px; height: 8px; padding: 0; border: 0; border-radius: 999px; background: var(--ui-dot); cursor: pointer;
    transition: width .5s cubic-bezier(.3,1.6,.4,1), background .3s; }
  .dots button.hd { background: transparent; box-shadow: inset 0 0 0 2px #ffffff60; }
  .dots button.on { width: 24px; background: var(--ui-hi); box-shadow: none; }
  .dots button.col { box-shadow: 0 3px 0 -1px #ffffff80; }
  .dots button.sub { width: 4px; height: 6px; margin: 1px -1px 0; border-radius: 2px; background: #ffffff26; }
  .dots button.sub.on { width: 12px; background: #f0f6fc; }
  body.light .dots button.col { box-shadow: 0 3px 0 -1px #1f232880; }
  body.light .dots button.sub { background: #1f232833; }
  body.light .dots button.sub.on { background: #1f2328; }
  /* in-slide steps (a slide's steps() hook): filled pips are shown steps, hollow ones are what → still runs;
     all filled and dimmed means → moves to the next slide */
  .stp { position: fixed; left: 50%; bottom: calc(22px + var(--sb)); transform: translateX(-50%); display: none; align-items: center; gap: 5px; z-index: 4; pointer-events: none;
    opacity: .55; transition: opacity .3s; color: var(--ui-fg); font: 500 11px/8px var(--mono); letter-spacing: .04em; }
  .stp.on { display: flex; }
  .stp.end { opacity: .22; }
  .stp i { width: 6px; height: 6px; border-radius: 999px; box-shadow: inset 0 0 0 1.5px var(--ui-dot); transition: background .25s, box-shadow .25s; }
  .stp i.d { background: var(--ui-hi); box-shadow: none; }
  body.light .stp { color: #424a53; }
  body.light .stp i { box-shadow: inset 0 0 0 1.5px #818b98; }
  body.light .stp i.d { background: #1f2328; }
  .prv-top .prv-stp { color: #9198a1; font-family: var(--mono); font-size: 13px; white-space: nowrap; }
  .prv-top .prv-stp:empty { display: none; }
  .prv-top .prv-stp.end { opacity: .55; }
  /* --- example column button (dock): only on a column's head and its examples --- */
  .vnb { position: fixed; right: calc(424px + var(--dock-extra, 0px) + var(--sr)); bottom: calc(10px + var(--sb)); height: 34px; padding: 0 10px 0 6px; display: none; align-items: center; gap: 4px; border: 1px solid var(--ui-line); border-radius: 8px;
    background: var(--ui-bg); color: var(--ui-fg); font: 600 13px/1 var(--mono); cursor: pointer; z-index: 5; transition: color .2s, border-color .2s, background .2s; touch-action: manipulation; }
  .vnb.on { display: flex; }
  .vnb:hover { color: var(--ui-hi); border-color: var(--ui-fg); }
  .vnb svg { width: 20px; height: 20px; display: block; flex: none; }
  .vnb.head { color: #0d1117; background: #f0f6fc; border-color: #f0f6fc; }
  .vnb.head svg { animation: vnudge 1.6s ease-in-out infinite; }
  @keyframes vnudge { 0%, 100% { transform: translateY(-2px); } 50% { transform: translateY(3px); } }
  .vnb.wiggle, .arrows button.wiggle { color: var(--ui-hi); border-color: var(--ui-fg); }
  :is(.vnb, .arrows button).wiggle svg { animation: vwiggle .5s ease-in-out 2; }
  @keyframes vwiggle { 0%, 100% { transform: rotate(0); } 20% { transform: rotate(-18deg); } 40% { transform: rotate(14deg); } 60% { transform: rotate(-10deg); } 80% { transform: rotate(6deg); } }
  @media (prefers-reduced-motion: reduce) { .vnb.head svg { animation: none; } :is(.vnb, .arrows button).wiggle svg { animation: vwiggle .5s step-end 1; transform: none; } }
  body.light .vnb { border-color: #9ea7b3; background: #e6eaefcc; color: #424a53; }
  body.light .vnb:hover { color: #1f2328; border-color: #818b98; }
  body.light .vnb.head { color: #ffffff; background: #1f2328; border-color: #1f2328; }
  /* --- band header --- */
  .bh-head { position: absolute; left: 140px; top: 170px; width: 960px; }
  .bh-head h2 { margin: 26px 0 0; font-size: 150px; line-height: .95; }
  .bh-head h2 .line { display: inline-block; white-space: nowrap; }
  .bh-many .bh-head { top: 140px; }
  .bh-many .bh-head h2 { font-size: 130px; }
  .bh-many .bh-sub { margin-top: 24px; font-size: 36px; line-height: 1.2; }
  .bh .l-grad .ch { background-image: linear-gradient(90deg, var(--bh), var(--bh2), #f0f6fc, var(--bh2), var(--bh)); }
  .active.bh .ch { animation: settle .7s cubic-bezier(.2,.9,.2,1) both calc(var(--i) * 30ms + .15s); }
  .bh-sub { margin: 34px 0 0; font-size: 40px; line-height: 1.25; color: #c9d1d9; font-variation-settings: "wght" 500, "wdth" var(--wdth); }
  .active .bh-sub { animation: rise .9s cubic-bezier(.2,.9,.2,1) both .45s; }
  .bh-head .kicker { display: flex; align-items: center; gap: 18px; }
  .bh-ic svg { display: block; width: 52px; height: 52px; fill: var(--bh); filter: drop-shadow(0 0 12px color-mix(in srgb, var(--bh) 60%, transparent)); }
  .bh-kt { padding-left: 18px; border-left: 2px solid currentColor; color: var(--bh2); }
  .bh-q { margin: 22px 0 0; padding-left: 22px; border-left: 4px solid var(--bh); font-size: 34px; line-height: 1.25; color: var(--bh2); font-variation-settings: "wght" 600, "wdth" var(--wdth); }
  .active .bh-q { animation: rise .9s cubic-bezier(.2,.9,.2,1) both .6s; }
  .bh-many .bh-q { margin-top: 16px; font-size: 30px; }
  .bh-map { position: absolute; right: 140px; top: 182px; display: flex; flex-direction: column; gap: 9px; }
  .bh-mrow { display: flex; align-items: center; gap: 5px; }
  .active .bh-mrow { animation: rise .7s cubic-bezier(.2,.9,.2,1) both calc(var(--i) * 45ms + .2s); }
  .bh-ml { width: 230px; font: 500 15px/1 var(--mono); letter-spacing: .08em; text-transform: uppercase; color: #9198a1; text-align: right; margin-right: 14px; }
  .bh-mrow.on .bh-ml { color: #f0f6fc; }
  .bh-mrow i { width: 16px; height: 12px; border-radius: 3px; background: #ffffff30; }
  .bh-mrow:not(.on) i { opacity: .4; }
  .bh-mrow i.hd { background: transparent; box-shadow: inset 0 0 0 2px #ffffff60; }
  .bh-mrow.on i { background: var(--bh); box-shadow: 0 0 14px var(--bh); }
  .bh-mrow.on i.hd { background: transparent; box-shadow: inset 0 0 0 2px var(--bh2); }
  .bh-row { position: absolute; left: 140px; right: 140px; bottom: calc(190px + var(--bh-lift, 0px)); margin: 0; padding: 0; list-style: none; display: flex; gap: 22px; }
  .bh-row li { cursor: pointer; touch-action: manipulation; -webkit-tap-highlight-color: transparent; flex: 1; min-width: 0; height: 170px; padding: 26px 28px; border: 1px solid #3d444d; border-top: 4px solid var(--bh); border-radius: 14px;
    background: #151b23cc; display: flex; flex-direction: column; justify-content: space-between; }
  .bh-row li:hover { border-color: var(--bh2); background: #1f2630cc; }
  .active .bh-row li { animation: rowin .8s cubic-bezier(.2,.9,.2,1) both calc(var(--i) * 75ms + .9s); }
  @keyframes rowin { from { opacity: 0; transform: translateX(120px); } to { opacity: 1; transform: none; } }
  .bh-n { font: 600 22px/1 var(--mono); color: var(--bh2); letter-spacing: .1em; display: flex; align-items: center; justify-content: space-between; gap: 8px; }
  .bh-k { font-size: .8em; letter-spacing: .02em; padding: 3px 8px; border-radius: 999px; color: #0d1117; background: var(--bh2); }
  .bh-row.many { display: grid; grid-template-columns: repeat(7, 1fr); bottom: 140px; }
  .bh-row.many.lots { grid-template-columns: repeat(10, 1fr); gap: 14px; }
  .bh-row.many.lots li { padding: 16px 14px; }
  .bh-row.many.lots .bh-t { font-size: 21px; }
  .bh-row.many li { height: 150px; padding: 18px 22px; }
  .bh-row.many .bh-t { font-size: 25px; display: -webkit-box; -webkit-box-orient: vertical; -webkit-line-clamp: 3; overflow: hidden; padding-bottom: .2em; margin-bottom: -.2em; }
  .bh-t { font-size: 28px; line-height: 1.15; font-variation-settings: "wght" 600, "wdth" var(--wdth); }
  .bh-row.chapters { bottom: calc(165px + var(--bh-lift, 0px)); align-items: start; gap: 26px; }
  .bh-chapter { flex: 1; min-width: 0; padding-top: 12px; border-top: 3px solid #3d444d; }
  .bh-chapter.cr-reveal-item { opacity: 1; transform: none; outline: none; }
  .bh-chapter.cr-reveal-current { border-color: var(--bh); }
  .bh-chapter h3 { margin: 0 0 12px; color: #9198a1; font: 650 30px/1.2 var(--sans); }
  .bh-chapter.cr-reveal-current h3 { color: var(--bh2); }
  .bh-chapter.cr-reveal-future ol { visibility: hidden; }
  .bh-chapter ol { display: grid; gap: 6px; margin: 0; padding: 0; list-style: none; }
  .bh-chapter li { flex-direction: row; justify-content: start; align-items: center; gap: 12px; height: auto; min-height: 48px; padding: 8px 12px; border-radius: 8px; border-top-width: 1px; }
  .active .bh-chapter li { animation: none; }
  .active .bh-chapter.cr-reveal-current li { animation: rise .35s ease-out both calc(var(--i) * 45ms); }
  html.motion-off .active .bh-chapter.cr-reveal-current li { animation: none; }
  @media (prefers-reduced-motion: reduce) { html .active .bh-chapter.cr-reveal-current li { animation: none; } }
  .bh-chapter .bh-n { flex: none; }
  .bh-chapter .bh-t { font-size: 23px; }
  .bh-step-cue { position: absolute; right: 0; top: calc(100% + 16px); margin: 0; color: var(--bh2); font: 500 20px/1.2 var(--mono); }
  /* light bands: dark ink, pale cards; --bh2 (accent[2]) is text there, so a light band's accent[2] must be dark */
  body.light .bh .l-grad .ch { background-image: linear-gradient(90deg, var(--bh), var(--bh2), #1f2328, var(--bh2), var(--bh)); }
  body.light .bh-sub { color: #424a53; }
  body.light .bh-ic svg { filter: none; }
  body.light .bh-ml { color: #59636e; }
  body.light .bh-mrow.on .bh-ml { color: #1f2328; }
  body.light .bh-mrow i { background: #1f232833; }
  body.light .bh-mrow i.hd { background: transparent; box-shadow: inset 0 0 0 2px #1f232866; }
  body.light .bh-mrow.on i { background: var(--bh); box-shadow: 0 0 10px color-mix(in srgb, var(--bh) 45%, transparent); }
  body.light .bh-mrow.on i.hd { background: transparent; box-shadow: inset 0 0 0 2px var(--bh2); }
  body.light .bh-row li { border-color: #d1d9e0; border-top-color: var(--bh); background: #ffffffcc; color: #1f2328; }
  body.light .bh-row li:hover { border-color: var(--bh2); background: #ffffff; }
  body.light .bh-k { color: #ffffff; }
  body.light .bh-chapter:not(.cr-reveal-current) { border-color: #afb8c1; }
  body.light .bh-chapter:not(.cr-reveal-current) h3 { color: #59636e; }
  .arrows { position: fixed; left: calc(12px + var(--sl)); bottom: calc(10px + var(--sb)); display: none; gap: 6px; z-index: 5; touch-action: manipulation; -webkit-user-select: none; user-select: none; }
  .arrows button { width: 34px; height: 34px; padding: 7px; border: 1px solid var(--ui-line); border-radius: 8px; background: var(--ui-bg);
    color: var(--ui-fg); cursor: pointer; transition: color .2s, border-color .2s; touch-action: manipulation; -webkit-tap-highlight-color: transparent; }
  .arrows button:hover { color: var(--ui-hi); border-color: var(--ui-fg); }
  .arrows button:disabled { opacity: .35; cursor: default; }
  .arrows svg { width: 100%; height: 100%; display: block; }
  body.compact-nav .dots { display: none; }
  body:is(.compact-nav, .step-nav) .arrows { display: flex; }
  /* compact dock: translucent after a few idle seconds (body.nav-idle); any touch, key or focus restores it. */
  body.compact-nav :is(.arrows, .stp, .vnb, .snd, .fzb, .smb, .ntb, .ksb, .wzb, .shb, .cr-dock-action, .drb, .tourp) { transition: opacity .4s, color .2s, border-color .2s, background .2s,
    transform .45s cubic-bezier(.2,.9,.2,1), bottom .45s cubic-bezier(.2,.9,.2,1); }
  body.compact-nav.nav-idle :is(.arrows, .vnb, .snd, .fzb, .smb, .ntb, .ksb, .wzb, .shb, .cr-dock-action, .drb, .tourp) { opacity: .4; }
  body.compact-nav.nav-idle .stp { opacity: .3; }
  body.compact-nav.nav-idle .stp.end { opacity: .15; }
  body.compact-nav.nav-idle :is(.arrows:has(:focus-visible), .arrows:has(.wiggle), .vnb.wiggle, .vnb:focus-visible, .snd:focus-visible, .fzb:focus-visible, .smb:focus-visible, .ntb:focus-visible, .ksb:focus-visible, .wzb:focus-visible, .shb:focus-visible, .cr-dock-action:focus-visible, .drb:focus-visible, .tourp:has(:focus-visible)) { opacity: 1; }
  @media (prefers-reduced-motion: reduce) { body.compact-nav :is(.arrows, .stp, .vnb, .snd, .fzb, .smb, .ntb, .ksb, .wzb, .shb, .cr-dock-action, .drb, .tourp) { transition: none; } }
  .snd, .fzb, .smb, .ntb, .ksb, .ccb, .vcb, .wzb, .shb, .cr-dock-action { position: fixed; right: calc(24px + var(--sr)); bottom: calc(10px + var(--sb)); width: 34px; height: 34px; padding: 6px; border: 1px solid var(--ui-line); border-radius: 8px;
    background: var(--ui-bg); color: var(--ui-fg); cursor: pointer; z-index: 5; transition: color .2s, border-color .2s, background .2s; }
  .snd:hover, .fzb:hover, .smb:hover, .ntb:hover, .ksb:hover, .ccb:hover, .vcb:hover, .wzb:hover, .shb:hover, .cr-dock-action:hover { color: var(--ui-hi); border-color: var(--ui-fg); }
  .snd svg, .fzb svg, .smb svg, .ntb svg, .ksb svg, .ccb svg, .vcb svg, .wzb svg, .shb svg, .cr-dock-action svg { width: 100%; height: 100%; display: block; }
  .fzb { right: calc(64px + var(--sr)); }
  .smb { right: calc(104px + var(--sr)); }
  .ntb { right: calc(144px + var(--sr)); }
  .ksb { right: calc(184px + var(--sr)); }
  /* share (S): a dialog that builds a deep link with kiosk, sound, tour, CC and voice options */
  .shb { right: calc(224px + var(--sr)); }
  /* break timer (Ctrl+3): beside share, and kept in kiosk mode (left of the presenter button) */
  .tmb { right: calc(264px + var(--sr)); }
  /* workflow wizard (W): only when create() receives config.wizard */
  .wzb { right: calc(304px + var(--sr)); }
  .wzb:hover { color: #e3b341; border-color: #d29922; }
  /* Deck tools share the wizard row when there is room, and the ink row on small screens. */
  .cr-toolbar { --offset: calc(304px + var(--wz, 0px)); position: fixed; right: calc(var(--offset) + var(--sr)); bottom: calc(10px + var(--sb));
    z-index: 5; display: flex; gap: 6px; max-width: calc(100vw - var(--offset) - var(--sr) - var(--sl) - 12px); overflow-x: auto; scrollbar-width: none; }
  .cr-toolbar > button { position: static; flex: none; fill: currentColor; }
  .cr-toolbar > button:focus-visible { outline: 2px solid currentColor; outline-offset: -3px; }
  body:is(.lobby, .rec) .cr-toolbar, .cr-toolbar:empty,
  body:not(.kiosk) .cr-toolbar > [data-visibility="kiosk"], body.kiosk .cr-toolbar > [data-visibility="show"] { display: none; }
  body:not(.kiosk) .cr-toolbar.separate { --offset: 24px; bottom: calc(52px + var(--sb)); }
  body.kiosk .cr-toolbar { --offset: 304px; }
  /* ink (ZoomIt-style annotations, see ---------- ink ----------): arrow, box and zoom tools left of the
     wizard and deck tools; the clear button shows only while the slide holds drawings */
  .drb { position: fixed; bottom: calc(10px + var(--sb)); width: 34px; height: 34px; padding: 6px; border: 1px solid var(--ui-line); border-radius: 8px;
    background: var(--ui-bg); color: var(--ui-fg); cursor: pointer; z-index: 5; transition: color .2s, border-color .2s, background .2s; }
  .drb:hover { color: var(--ui-hi); border-color: var(--ui-fg); }
  .drb svg { width: 100%; height: 100%; display: block; }
  .drb.ar { right: calc(304px + var(--dock-extra, 0px) + var(--sr)); }
  .drb.bx { right: calc(344px + var(--dock-extra, 0px) + var(--sr)); }
  .drb.zm { right: calc(384px + var(--dock-extra, 0px) + var(--sr)); }
  .drb.cl { right: calc(424px + var(--dock-extra, 0px) + var(--sr)); display: none; }
  .drb.cl.on { display: block; }
  @media (width > 900px) {
    body:has(.drb.cl.on) .vnb { right: calc(464px + var(--dock-extra, 0px) + var(--sr)); }
  }
  .drb[aria-pressed="true"] { color: var(--ink); border-color: var(--ink); box-shadow: inset 0 -3px var(--ink); }
  body.light .drb { border-color: #9ea7b3; background: #e6eaefcc; color: #424a53; }
  body.light .drb:hover { color: #1f2328; border-color: #818b98; }
  body.light .drb[aria-pressed="true"] { color: var(--ink); border-color: var(--ink); }
  .ink { position: absolute; inset: 0; width: 100%; height: 100%; pointer-events: none; z-index: 40; overflow: visible; }
  .ink * { fill: none; stroke-linecap: round; stroke-linejoin: round; }
  .ink-pad { position: fixed; inset: 0; z-index: 4; display: none; cursor: crosshair; touch-action: none; }
  body:is(.inking, .zooming) .ink-pad { display: block; }
  /* zoom: the stage magnifies around the pointer; the eased move is only for turning it on, off or a key step */
  .stage.zt { transition: transform .3s cubic-bezier(.2, .7, .2, 1); }
  .ntb[aria-pressed="true"] { color: #f0f6fc; border-color: currentColor; box-shadow: inset 0 -3px currentColor; }
  body.light .ntb[aria-pressed="true"] { color: #1f2328; }
  /* kiosk mode: slides rotate on their own; the chrome hides except the stop button and the sound toggle beside it,
     which fade when idle */
  body.kiosk :is(.dots, .arrows, .stp, .vnb, .fzb, .smb, .ntb, .wzb, .shb, .drb, .ink-pad, .tourp, .notes, .progress) { display: none !important; }
  body.kiosk :is(.ksb, .snd) { opacity: 1; color: #f0f6fc; border-color: #f0f6fc; transition: opacity .4s, color .2s, border-color .2s; }
  body.kiosk .snd { right: calc(144px + var(--sr)); }
  body.kiosk.nav-idle :is(.ksb, .snd):not(:focus-visible) { opacity: 0; }
  body.light.kiosk :is(.ksb, .snd) { color: #1f2328; border-color: #1f2328; }
  /* closed captioning (CC): kiosk mode with the muted-TV captions of a bar or an airport gate. Two speakers talk each
     slide through as roll-up speech-to-text, uppercase in black boxes over the bottom of the ${W}x${H} frame, or below it in a tall window's letterbox (fit). */
  .ccb { display: none; }
  body.kiosk .ccb { display: block; right: calc(104px + var(--sr)); opacity: 1; color: #f0f6fc; border-color: #f0f6fc; transition: opacity .4s, color .2s, border-color .2s; }
  body.kiosk.nav-idle .ccb:not(:focus-visible) { opacity: 0; }
  body.light.kiosk .ccb { color: #1f2328; border-color: #1f2328; }
  .ccb[aria-pressed="true"] { box-shadow: inset 0 -3px currentColor; }
  /* voice (V): kiosk mode reads each slide's caption lines aloud from the deck's recorded voice track, or with the
     browser's own speech synthesis; the button sits beside CC in the kiosk dock and stays disabled where neither plays */
  .vcb { display: none; }
  body.kiosk .vcb { display: block; right: calc(64px + var(--sr)); opacity: 1; color: #f0f6fc; border-color: #f0f6fc; transition: opacity .4s, color .2s, border-color .2s; }
  body.kiosk.nav-idle .vcb:not(:focus-visible) { opacity: 0; }
  body.light.kiosk .vcb { color: #1f2328; border-color: #1f2328; }
  .vcb[aria-pressed="true"] { box-shadow: inset 0 -3px currentColor; }
  body.kiosk .vcb:disabled { opacity: .35; cursor: not-allowed; }
  /* presenter window (see ---------- presenter ----------): its dock button shows only in kiosk mode, left of the stop button */
  .pwb { display: none; position: fixed; right: calc(224px + var(--sr)); bottom: calc(10px + var(--sb)); width: 34px; height: 34px; padding: 6px; border: 1px solid #f0f6fc; border-radius: 8px;
    background: var(--ui-bg); color: #f0f6fc; cursor: pointer; z-index: 5; transition: opacity .4s, color .2s, border-color .2s; }
  .pwb svg { width: 100%; height: 100%; display: block; }
  body.kiosk .pwb { display: block; }
  body.kiosk.nav-idle .pwb:not(:focus-visible) { opacity: 0; }
  body.light.kiosk .pwb { color: #1f2328; border-color: #1f2328; background: #e6eaefcc; }
  .pwb[aria-pressed="true"] { box-shadow: inset 0 -3px currentColor; }
  /* break timer and deck tools in kiosk mode, left of the presenter button */
  body.kiosk .cr-dock-action { opacity: 1; color: #f0f6fc; border-color: #f0f6fc; transition: opacity .4s, color .2s, border-color .2s; }
  body.kiosk.nav-idle .cr-dock-action:not(:focus-visible) { opacity: 0; }
  body.light.kiosk .cr-dock-action { color: #1f2328; border-color: #1f2328; }
  /* the presenter window: the live slide on the left (the deck's own stage, synced with the audience window), and a
     side panel with the clock, elapsed time, next slide, speaker notes and controls */
  body.presenter :is(.dots, .arrows, .stp, .vnb, .snd, .fzb, .smb, .ntb, .ksb, .ccb, .vcb, .pwb, .tmb, .wzb, .shb, .drb, .tourp, .notes, .progress, .cc) { display: none !important; }
  .prv { display: none; }
  body.presenter .prv { position: fixed; top: 0; right: 0; bottom: 0; width: var(--pvw); z-index: 6; display: flex; flex-direction: column; gap: 14px; padding: 16px 18px;
    background: #0d1117; border-left: 1px solid #3d444d; color: #f0f6fc; font: 400 15px/1.4 var(--sans); }
  .prv-top { position: fixed; left: 0; top: 0; right: var(--pvw); height: 44px; display: none; align-items: center; gap: 14px; padding: 0 18px; z-index: 6;
    background: #0d1117cc; border-bottom: 1px solid #3d444d; font: 500 14px/1 var(--mono); color: #9198a1; }
  body.presenter .prv-top { display: flex; }
  .prv-top b { color: #f0f6fc; font-weight: 600; }
  .prv-top .prv-ttl { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; color: #f0f6fc; font-family: var(--sans); font-size: 16px; }
  .prv-st { margin-left: auto; display: flex; align-items: center; gap: 8px; white-space: nowrap; }
  .prv-st i { width: 9px; height: 9px; border-radius: 50%; border: 2px solid #ffa657; }
  .prv-st.on i { border-color: #4493f8; background: #4493f8; }
  .prv-time { display: flex; align-items: center; gap: 12px; }
  .prv-el { font: 600 44px/1 var(--mono); letter-spacing: .02em; font-variant-numeric: tabular-nums; }
  .prv-el.paused { color: #9198a1; }
  .prv-clk { margin-left: auto; font: 500 20px/1 var(--mono); color: #9198a1; font-variant-numeric: tabular-nums; }
  .prv h3 { margin: 0; font: 600 12px/1 var(--mono); letter-spacing: .12em; text-transform: uppercase; color: #9198a1; }
  .prv-next { position: relative; width: 100%; aspect-ratio: 16 / 9; overflow: hidden; border: 1px solid #3d444d; border-radius: 8px; background: #0d1117; flex: none; }
  .prv-ns { position: absolute; left: 0; top: 0; transform-origin: 0 0; transform: scale(var(--pvs, .15)); overflow: hidden; pointer-events: none; }
  body.presenter .stage { overflow: hidden; }
  .prv-ns .slide { visibility: visible; }
  /* the preview is a still of the next slide: every entrance animation jumps to its end and holds */
  .prv-ns *, .prv-ns *::before, .prv-ns *::after, .prv-ns .slide { animation-delay: -60s !important; animation-play-state: paused !important; transition: none !important; }
  .prv-end { position: absolute; inset: 0; display: flex; align-items: center; justify-content: center; color: #9198a1; font: 500 16px/1 var(--mono); }
  .prv-nt { font-size: 14px; color: #c9d1d9; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
  .prv-notes { flex: 1; min-height: 0; overflow-y: auto; overscroll-behavior: contain; padding: 14px 16px; border: 1px solid #3d444d; border-radius: 8px; background: #151b23;
    font: 400 20px/1.5 var(--sans); white-space: pre-line; overflow-wrap: anywhere; }
  .prv-notes:empty::before { content: "No speaker notes for this slide."; color: #9198a1; }
  .prv-notes .cue { display: grid; grid-template-columns: 5.5em 1fr; align-items: baseline; gap: 4px 16px; margin: 0; }
  .prv-notes .cue + .cue { margin-top: 14px; padding-top: 14px; border-top: 1px solid #3d444d; }
  .prv-notes .cue-k { font: 600 13px/1.4 var(--mono); letter-spacing: .08em; text-transform: uppercase; color: #79c0ff; white-space: nowrap; }
  .prv-ctl { display: flex; flex-wrap: wrap; gap: 8px; }
  .prv-ctl button { height: 38px; min-width: 38px; padding: 0 10px; display: inline-flex; align-items: center; justify-content: center; gap: 6px; border: 1px solid #3d444d; border-radius: 8px;
    background: #151b23; color: #c9d1d9; font: 600 13px/1 var(--mono); cursor: pointer; }
  .prv-ctl button:hover { color: #f0f6fc; border-color: #9198a1; }
  .prv-ctl button:disabled { opacity: .35; cursor: default; }
  .prv-ctl button[aria-pressed="true"] { color: var(--ink); border-color: var(--ink); box-shadow: inset 0 -3px var(--ink); }
  .prv-ctl svg { width: 20px; height: 20px; display: block; flex: none; }
  .prv-ctl .gap { flex: 1; min-width: 4px; }
  .cc { position: fixed; inset: 0; z-index: 4; pointer-events: none; overflow: hidden; display: none; }
  body.cc-on .cc { display: block; }
  .cc-f { position: absolute; left: 50%; top: 50%; width: ${W}px; height: ${H}px; transform-origin: 0 0; }
  .cc-box { position: absolute; left: 50%; bottom: 72px; transform: translateX(-50%); display: flex; flex-direction: column; align-items: flex-start; }
  .cc-box div { padding: 4px 18px; background: #000000e0; color: #fff; font: 600 38px/1.3 var(--mono); letter-spacing: .02em; text-transform: uppercase; white-space: pre; }
  .cc-box div:empty { display: none; }
  .snd .waves { transition: opacity .2s; }
  .snd .x { opacity: 0; transition: opacity .2s; }
  .snd.off .waves { opacity: 0; }
  .snd.off .x { opacity: 1; }
  .snd.flash { color: #f0f6fc; border-color: #f0f6fc; }
  .notes { position: fixed; left: 24px; right: 24px; bottom: calc(50px + var(--sb)); max-width: 900px; margin: 0 auto; padding: 18px 22px;
    background: #151b23f0; border: 1px solid #3d444d; border-radius: 12px; color: #f0f6fc; font: 400 18px/1.55 var(--sans); z-index: 6; display: none;
    white-space: pre-line; overflow-wrap: anywhere; max-height: calc(100dvh - 140px); overflow-y: auto; overscroll-behavior: contain; }
  .notes.on { display: block; }
  body:not(.compact-nav) .notes { left: 330px; }
  @media (width > 900px) { body:has(.cr-toolbar.separate) .notes { bottom: calc(94px + var(--sb)); } }
  /* Labelled cues ("What: ...") get a label column and a divider so each reads as its own block. */
  .notes .cue { display: grid; grid-template-columns: 5.5em 1fr; align-items: baseline; gap: 4px 16px; margin: 0; }
  .notes .cue + .cue { margin-top: 14px; padding-top: 14px; border-top: 1px solid #3d444d; }
  .notes .cue-k { font: 600 13px/1.4 var(--mono); letter-spacing: .08em; text-transform: uppercase; color: #79c0ff; white-space: nowrap; }
  /* narrower windows give the drawing tools their own right-aligned row above the dock, clear of the compact arrows */
  @media (max-width: 900px) {
    body:not(.kiosk) .cr-toolbar.separate { --offset: 144px; }
    body:not(.kiosk):has(.drb.cl.on) .cr-toolbar.separate { --offset: 184px; }
    .drb { bottom: calc(52px + var(--sb)); }
    .drb.ar { right: calc(24px + var(--sr)); }
    .drb.bx { right: calc(64px + var(--sr)); }
    .drb.zm { right: calc(104px + var(--sr)); }
    .drb.cl { right: calc(144px + var(--sr)); }
    .vnb { right: calc(304px + var(--wz, 0px) + var(--sr)); }
    .notes { bottom: calc(94px + var(--sb)); }
  }
  @media (max-width: 640px) {
    body:not(.kiosk) .cr-toolbar.separate { bottom: calc(94px + var(--sb)); }
    body.kiosk .cr-toolbar { --offset: 224px; bottom: calc(52px + var(--sb)); }
    .snd, .fzb, .smb, .ntb, .ksb, .vnb { bottom: calc(52px + var(--sb)); }
    /* kiosk's stop and sound buttons move up a row: the presenter button closes up beside captions */
    .pwb { right: calc(144px + var(--sr)); }
    .tmb { right: calc(184px + var(--sr)); }
    /* the tools row is full on a phone: the column button keeps its old slot and the wizard joins the arrows' row, at the left */
    .vnb { right: calc(224px + var(--sr)); }
    .wzb { right: auto; left: calc(12px + var(--sl)); }
    .shb { right: auto; left: calc(52px + var(--sl)); }
    body:not(.kiosk) .tmb { right: auto; left: calc(92px + var(--sl)); }
    /* The drawing tools take a third row above the tools row. */
    .drb { bottom: calc(94px + var(--sb)); }
    .drb.zm { right: calc(104px + var(--sr)); }
    .drb.cl { right: calc(144px + var(--sr)); }
    /* Translate rather than switch anchors so the arrows can slide beneath the toolbar. */
    .arrows { transform: translateX(calc(100vw - 100% - 36px - var(--sl) - var(--sr))); }
    .notes { bottom: calc(136px + var(--sb)); padding: 14px 16px; font-size: 16px; line-height: 1.5; }
    .notes .cue { grid-template-columns: 1fr; }
    .notes .cue + .cue { margin-top: 12px; padding-top: 12px; }
  }

  /* --- slide search (full-screen dialog) --- */
  .fz { position: fixed; inset: 0; width: 100%; height: 100%; max-width: none; max-height: none; margin: 0; padding: 0; border: 0;
    background: #0d1117f7; -webkit-backdrop-filter: blur(8px); backdrop-filter: blur(8px); color: #f0f6fc; font-family: var(--sans); z-index: 20; }
  .fz[open] { display: flex; justify-content: center; }
  .fz::backdrop { background: transparent; }
  .fz-box { width: min(980px, calc(100% - 32px)); margin-top: max(16px, 7vh); max-height: calc(100% - max(32px, 14vh)); display: flex; flex-direction: column; gap: 12px; }
  .fz-bar { display: flex; gap: 10px; align-items: center; }
  .fz-in { flex: 1; min-width: 0; font: 500 clamp(20px, 3vw, 30px)/1.2 var(--sans); color: inherit; background: #151b23; border: 1px solid #3d444d;
    border-radius: 12px; padding: 14px 18px; outline: none; }
  .fz-in:focus { border-color: #ab7df8; box-shadow: 0 0 0 3px #ab7df840; }
  .fz-x { font: 600 14px/1 var(--mono); color: #9198a1; background: #151b23; border: 1px solid #3d444d; border-radius: 8px; padding: 10px 12px; cursor: pointer; }
  .fz-x:hover { color: #f0f6fc; border-color: #9198a1; }
  .fz-st { font: 500 14px/1 var(--mono); color: #9198a1; letter-spacing: .06em; }
  .fz-list { list-style: none; margin: 0; padding: 0; overflow-y: auto; display: flex; flex-direction: column; gap: 6px; }
  .fz-list li { display: grid; grid-template-columns: 3.2em 1fr; gap: 4px 12px; padding: 12px 16px; border: 1px solid transparent; border-radius: 10px; cursor: pointer; }
  .fz-list li:hover { background: #151b23; }
  .fz-list li[aria-selected="true"] { background: #1f2630; border-color: #ab7df8; }
  .fz-n { grid-row: span 2; font: 600 18px/1.4 var(--mono); color: #ab7df8; letter-spacing: .06em; }
  .fz-t { font-size: 20px; font-weight: 600; line-height: 1.3; }
  .fz-b { font: 500 13px/1 var(--mono); color: #9198a1; margin-left: 10px; letter-spacing: .04em; }
  .fz-k { font: 500 13px/1 var(--mono); color: #9198a1; margin-left: 8px; padding: 3px 6px; border: 1px solid #3d444d; border-radius: 6px; letter-spacing: .02em; white-space: nowrap; }
  .fz-s { font-size: 15px; line-height: 1.4; color: #c9d1d9; overflow: hidden; display: -webkit-box; -webkit-box-orient: vertical; -webkit-line-clamp: 2; }
  .fz mark { background: #ab7df859; color: inherit; border-radius: 3px; }
  body.light .fz { background: #f6f8faf5; color: #1f2328; }
  body.light .fz-in, body.light .fz-x { background: #ffffff; border-color: #9ea7b3; color: #1f2328; }
  body.light .fz-list li:hover { background: #eaeef2; }
  body.light .fz-list li[aria-selected="true"] { background: #ffffff; border-color: #8250df; }
  body.light .fz-n { color: #8250df; }
  body.light .fz-s { color: #424a53; }
  body.light .fz-st, body.light .fz-b, body.light .fz-k { color: #59636e; }
  body.light .fz-k { border-color: #d1d9e0; }
  body.light .fz mark { background: #8250df33; }

  /* --- slide map (full-screen overview: a header per band above a grid with one tile per slide) --- */
  .smp { position: fixed; inset: 0; width: 100%; height: 100%; max-width: none; max-height: none; margin: 0; padding: 0; border: 0;
    background: #0d1117f7; -webkit-backdrop-filter: blur(8px); backdrop-filter: blur(8px); color: #f0f6fc; font-family: var(--sans); z-index: 20; }
  .smp[open] { display: flex; flex-direction: column; }
  .smp::backdrop { background: transparent; }
  .smp-bar { display: flex; flex-wrap: wrap; align-items: center; gap: 12px; padding: 16px 24px 8px; }
  .smp-h { flex: 1; margin: 0; font: 600 14px/1 var(--mono); letter-spacing: .1em; text-transform: uppercase; color: #9198a1; }
  .smp-body { flex: 1; min-height: 0; overflow-y: auto; padding: 8px 24px 24px; display: flex; flex-direction: column; gap: 18px; }
  .smp-bar .smp-scheme:disabled { opacity: .5; cursor: not-allowed; }
  .smp-ver { font: 500 12px/1 var(--mono); color: #9198a1; text-decoration: none; }
  a.smp-ver:hover { text-decoration: underline; text-underline-offset: .15em; }
  .smp-bar .smp-a11y {
    min-block-size: 44px; padding: 6px; border: 0; background: transparent; color: inherit;
    font: 600 .875rem/1.3 var(--sans); text-decoration: underline; text-underline-offset: .15em;
  }
  .smp-row { display: flex; flex-direction: column; gap: 8px; }
  .smp-l { display: flex; align-items: baseline; gap: 10px; margin: 0; padding-bottom: 6px; border-bottom: 1px solid color-mix(in srgb, var(--c) 45%, transparent);
    font: 600 13px/1.3 var(--mono); letter-spacing: .06em; text-transform: uppercase; color: var(--c); }
  .smp-l small { font: 500 11px/1 var(--mono); letter-spacing: .04em; text-transform: none; color: #9198a1; }
  /* tiles fill the width: as many 150px+ columns as fit; a pattern's block reuses the same tracks (subgrid) so its examples align */
  .smp-tiles { display: grid; grid-template-columns: repeat(auto-fill, minmax(150px, 1fr)); gap: 6px; align-items: stretch; }
  .smp-col { grid-column: var(--gc, 1 / -1); display: grid; grid-template-columns: subgrid; gap: 6px; align-items: start; }
  .smp-kids { grid-column: 2 / -1; display: grid; grid-template-columns: subgrid; gap: 6px; align-items: stretch; padding-left: 8px; border-left: 2px dotted var(--c); }
  .smp-t { min-width: 0; min-height: 58px; display: flex; flex-direction: column; gap: 4px; text-align: left; padding: 8px 10px; border: 1px solid #3d444d;
    border-left: 3px solid var(--c); border-radius: 8px; background: #151b23; color: inherit; cursor: pointer; font: 500 13px/1.3 var(--sans); }
  .smp-t b { display: flex; font: 600 11px/1 var(--mono); color: #9198a1; letter-spacing: .06em; }
  .smp-t b i { margin-left: auto; font-style: normal; color: var(--c); }
  .smp-t span { overflow: hidden; display: -webkit-box; -webkit-box-orient: vertical; -webkit-line-clamp: 2; }
  .smp-t.hd { background: transparent; border-style: dashed; border-left-style: solid; }
  .smp-t.sub { min-height: 44px; font-size: 12px; border-left-style: dotted; opacity: .85; }
  .smp-t:hover { background: #1f2630; border-color: #9198a1; border-left-color: var(--c); }
  .smp-t.on { box-shadow: 0 0 0 2px var(--c); }
  .smp-t:focus-visible { outline: 3px solid #ab7df8; outline-offset: 2px; }
  /* staggered entrance: the dialog is display:none while closed, so every open replays it; --d is set per tile, header and rule on open */
  @keyframes smp-in { from { opacity: 0; transform: translateY(16px) scale(.94); } }
  @keyframes smp-hd { from { opacity: 0; transform: translateX(-24px); } }
  @keyframes smp-fade { from { border-left-color: transparent; } }
  .smp[open] .smp-t { animation: smp-in .42s cubic-bezier(.2, .8, .2, 1) var(--d, 0ms) backwards; }
  .smp[open] .smp-l { animation: smp-hd .42s cubic-bezier(.2, .8, .2, 1) var(--d, 0ms) backwards; }
  .smp[open] .smp-kids { animation: smp-fade .42s ease-out var(--d, 0ms) backwards; }
  @media (prefers-reduced-motion: reduce) { .smp[open] .smp-t, .smp[open] .smp-l, .smp[open] .smp-kids { animation: none; } }
  @media (max-width: 640px) { .smp-tiles { grid-template-columns: repeat(2, minmax(0, 1fr)); } .smp-kids { grid-column: 1 / -1; } }
  body.light .smp { background: #f6f8faf5; color: #1f2328; }
  body.light .smp-t { background: #ffffff; border-color: #9ea7b3; border-left-color: var(--c); }
  body.light .smp-t.hd { background: transparent; }
  body.light .smp-t:hover { background: #eaeef2; }
  body.light .smp-h, body.light .smp-ver, body.light .smp-t b, body.light .smp-l small { color: #59636e; }
  body.light .smp-l { color: #1f2328; }
  /* tours: dimmed tiles are outside the current tour; the tours list sits at the very bottom of the map */
  .smp-t.out { opacity: .35; }
  .smp-tl { display: flex; flex-wrap: wrap; gap: 8px; }
  .smp-tb { display: flex; flex-direction: column; gap: 5px; min-width: 180px; max-width: 340px; text-align: left; padding: 10px 12px; border: 1px solid #3d444d;
    border-left: 3px solid var(--c); border-radius: 8px; background: #151b23; color: inherit; cursor: pointer; font: 500 13px/1.3 var(--sans); }
  .smp-tb b { font-weight: 600; font-size: 14px; }
  .smp-tb span { font: 500 11px/1.35 var(--mono); color: #9198a1; }
  .smp-tb:hover { background: #1f2630; border-color: #9198a1; border-left-color: var(--c); }
  .smp-tb[aria-pressed="true"] { box-shadow: 0 0 0 2px var(--c); }
  .smp-tb.design { border-style: dashed; border-left-style: solid; border-left-color: #db6d28; background: transparent; }
  .smp-tb:focus-visible, .smp-db:focus-visible, .smp-d input:focus-visible { outline: 3px solid #ab7df8; outline-offset: 2px; }
  /* design mode: tiles toggle (a check box drawn before the number), band headings get a whole-band checkbox, the bar below holds the link */
  .smp-bx { display: none; width: 16px; height: 16px; margin: 0; align-self: center; accent-color: #4493f8; cursor: pointer; }
  .smp.design .smp-bx { display: block; }
  .smp.design .smp-t { position: relative; padding-left: 30px; }
  .smp.design .smp-t::before { content: ""; position: absolute; left: 9px; top: 8px; width: 13px; height: 13px; border: 1.5px solid #9198a1; border-radius: 3px;
    font: 700 11px/13px var(--mono); text-align: center; color: #0d1117; }
  .smp.design .smp-t[aria-pressed="true"] { border-color: #4493f8; border-left-color: var(--c); background: #4493f81f; }
  .smp.design .smp-t[aria-pressed="true"]::before { content: "✓"; background: #4493f8; border-color: #4493f8; }
  .smp.design .smp-t[aria-pressed="false"] { opacity: .5; }
  /* an example whose pattern is not picked cannot be picked: dashed and faint, with a struck box */
  .smp.design .smp-t.off { opacity: .25; border-style: dashed; cursor: not-allowed; }
  .smp.design .smp-t.off::before { content: ""; background: linear-gradient(to top right, transparent 45%, #9198a1 45% 55%, transparent 55%); }
  .smp-d { display: none; flex-wrap: wrap; align-items: center; gap: 8px; padding: 12px 24px calc(14px + var(--sb)); border-top: 1px solid #3d444d; background: #0d1117; }
  .smp.design .smp-d { display: flex; }
  .smp-dc { font: 600 13px/1 var(--mono); color: #f0f6fc; margin-right: 6px; }
  .smp-db, .smp-d input { font: 600 13px/1 var(--mono); color: #c9d1d9; background: #151b23; border: 1px solid #3d444d; border-radius: 8px; padding: 9px 12px; }
  .smp-db { cursor: pointer; }
  .smp-db:hover:not(:disabled) { color: #f0f6fc; border-color: #9198a1; }
  .smp-db:disabled { opacity: .4; cursor: default; }
  .smp-db.go { color: #0d1117; background: #4493f8; border-color: #4493f8; }
  .smp-dt { width: 200px; }
  .smp-dl { flex: 1; min-width: 200px; font-weight: 500 !important; color: #9198a1 !important; }
  body.light .smp-tb { background: #ffffff; border-color: #9ea7b3; border-left-color: var(--c); }
  body.light .smp-tb.design { background: transparent; border-left-color: #bc4c00; }
  body.light .smp-tb span { color: #59636e; }
  body.light .smp-d { background: #f6f8fa; border-color: #9ea7b3; }
  body.light .smp-dc { color: #1f2328; }
  /* --- share dialog (S): options become hash parameters of a deep link that starts the deck --- */
  .shr { width: min(600px, calc(100% - 32px)); max-height: calc(100% - 32px); padding: 0; border: 1px solid #3d444d; border-radius: 14px; background: #0d1117; color: #f0f6fc;
    font-family: var(--sans); overflow-y: auto; }
  .shr::backdrop { background: #0d1117b3; -webkit-backdrop-filter: blur(6px); backdrop-filter: blur(6px); }
  .shr-b { display: flex; flex-direction: column; gap: 14px; padding: 18px 20px 20px; }
  .shr-bar { display: flex; align-items: center; gap: 12px; }
  .shr-h { flex: 1; margin: 0; font: 600 14px/1 var(--mono); letter-spacing: .1em; text-transform: uppercase; color: #9198a1; }
  .shr-g { display: grid; grid-template-columns: repeat(auto-fill, minmax(240px, 1fr)); gap: 8px; }
  .shr-o { display: flex; align-items: center; gap: 12px; padding: 10px 12px; border: 1px solid #3d444d; border-left: 3px solid #3d444d; border-radius: 8px; background: #151b23; cursor: pointer;
    font: 600 15px/1.3 var(--sans); }
  .shr-o input { flex: none; width: 16px; height: 16px; margin: 0; accent-color: #4493f8; cursor: inherit; }
  .shr-o small { display: block; margin-top: 3px; font: 500 11px/1.35 var(--mono); color: #9198a1; }
  .shr-o:has(input:checked) { border-color: #4493f8; background: #4493f81f; }
  .shr-o:has(input:disabled) { opacity: .45; cursor: not-allowed; }
  .shr-o:has(:focus-visible) { outline: 3px solid #ab7df8; outline-offset: 2px; }
  .shr-tl { display: flex; align-items: center; gap: 10px; font: 600 13px/1 var(--mono); color: #9198a1; letter-spacing: .04em; }
  .shr-sel, .shr-in, .shr-db { font: 600 13px/1 var(--mono); color: #c9d1d9; background: #151b23; border: 1px solid #3d444d; border-radius: 8px; padding: 9px 12px; }
  .shr-sel { flex: 1; min-width: 0; cursor: pointer; }
  .shr-l { display: flex; flex-wrap: wrap; gap: 8px; }
  .shr-in { flex: 1; min-width: 200px; font-weight: 500; color: #9198a1; }
  /* PDF and video slide picker: a collapsed summary that opens into check boxes per slide, grouped by band */
  .shr-pk { border: 1px solid #3d444d; border-radius: 8px; background: #151b23; }
  .shr-pk[aria-invalid="true"] { border-color: #db6d28; }
  .shr-pk > summary { display: flex; align-items: center; gap: 10px; padding: 10px 12px; cursor: pointer; font: 600 13px/1 var(--mono); color: #9198a1; letter-spacing: .04em;
    list-style: none; }
  .shr-pk > summary::-webkit-details-marker { display: none; }
  .shr-pk > summary::before { content: "▸"; color: #9198a1; transition: transform .15s; }
  .shr-pk[open] > summary::before { transform: rotate(90deg); }
  .shr-pk > summary:focus-visible { outline: 3px solid #ab7df8; outline-offset: 2px; border-radius: 8px; }
  .shr-pk-n { color: #f0f6fc; letter-spacing: 0; }
  .shr-pk-b { display: flex; flex-direction: column; gap: 8px; padding: 0 12px 12px; }
  .shr-pk-f { min-width: 140px; }
  .shr-pk-l { display: flex; flex-direction: column; gap: 10px; max-height: min(44vh, 360px); overflow-y: auto; padding: 2px; }
  .shr-pk-g { display: grid; grid-template-columns: repeat(auto-fill, minmax(220px, 1fr)); gap: 2px 10px; }
  .shr-pk-h, .shr-pk-s { display: flex; align-items: center; gap: 8px; min-width: 0; padding: 4px 6px; border-radius: 6px; cursor: pointer; }
  .shr-pk-h { grid-column: 1 / -1; border-radius: 0 6px 6px 0; box-shadow: inset 3px 0 0 var(--c, #3d444d); font: 600 12px/1.3 var(--mono); color: #f0f6fc; letter-spacing: .04em; text-transform: uppercase; }
  .shr-pk-s { font: 500 13px/1.3 var(--sans); color: #c9d1d9; }
  .shr-pk-s span { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .shr-pk-s.hd span { font-style: italic; color: #9198a1; }
  .shr-pk-h:hover, .shr-pk-s:hover { background: #1f2630; }
  .shr-pk input[type="checkbox"] { flex: none; width: 15px; height: 15px; margin: 0; accent-color: #4493f8; cursor: inherit; }
  .shr-pk :is(.shr-pk-h, .shr-pk-s):has(:focus-visible) { outline: 3px solid #ab7df8; outline-offset: 1px; }
  .shr-pk-e { margin: 0; font: 500 12px/1.4 var(--mono); color: #9198a1; }
  .shr-code { flex-basis: 100%; line-height: 1.45; resize: vertical; word-break: break-all; }
  .shr [hidden] { display: none; }
  .shr-seg { display: inline-flex; align-self: flex-start; padding: 3px; gap: 3px; border: 1px solid #3d444d; border-radius: 8px; background: #151b23; }
  .shr-seg label { position: relative; padding: 7px 16px; border-radius: 6px; font: 600 13px/1 var(--mono); color: #9198a1; cursor: pointer; }
  .shr-seg input { position: absolute; inset: 0; margin: 0; opacity: 0; cursor: inherit; }
  .shr-seg label:has(input:checked) { color: #0d1117; background: #4493f8; }
  .shr-seg label:has(:focus-visible) { outline: 3px solid #ab7df8; outline-offset: 2px; }
  .shr-note { flex-wrap: wrap; margin: 0; line-height: 1.4; }
  .shr-note b { color: #f0f6fc; }
  .shr-note span { font-weight: 500; letter-spacing: 0; }
  .shr-db { cursor: pointer; }
  .shr-db:hover { color: #f0f6fc; border-color: #9198a1; }
  .shr-db.go { color: #0d1117; background: #4493f8; border-color: #4493f8; }
  .shr-db:disabled { opacity: .55; cursor: progress; }
  .shr-pdf-s { margin: 0; min-height: 1.4em; font: 500 12px/1.4 var(--mono); color: #9198a1; }
  .shr-pdf-s.err { color: #ffa657; }
  .shr-vo { display: flex; flex-direction: column; gap: 10px; }
  .shr-vid { display: block; width: 100%; max-height: 40vh; aspect-ratio: 16 / 9; background: #000; border: 1px solid #3d444d; border-radius: 6px; }
  .shr-pdf-p { width: 100%; height: 6px; border-radius: 999px; overflow: hidden; background: #151b23; border: 1px solid #3d444d; }
  .shr-pdf-p i { display: block; height: 100%; width: 0; background: #4493f8; }
  .shr :is(.shr-sel, .shr-in, .shr-db):focus-visible { outline: 3px solid #ab7df8; outline-offset: 2px; }
  body.light .shr { background: #f6f8fa; color: #1f2328; border-color: #9ea7b3; }
  body.light :is(.shr-o, .shr-sel, .shr-in, .shr-db, .shr-pk) { background: #ffffff; border-color: #9ea7b3; color: #1f2328; }
  body.light :is(.shr-pk-n, .shr-pk-h) { color: #1f2328; }
  body.light .shr-pk-s { color: #1f2328; }
  body.light :is(.shr-pk-h, .shr-pk-s):hover { background: #f6f8fa; }
  body.light .shr-o:has(input:checked) { border-color: #0969da; background: #0969da14; }
  body.light :is(.shr-h, .shr-tl, .shr-o small, .shr-in) { color: #59636e; }
  body.light .shr-db.go { color: #ffffff; background: #0969da; border-color: #0969da; }
  body.light .shr-seg { background: #ffffff; border-color: #9ea7b3; }
  body.light .shr-seg label { color: #59636e; }
  body.light .shr-seg label:has(input:checked) { color: #ffffff; background: #0969da; }
  body.light .shr-note b { color: #1f2328; }
  body.light .shr-pdf-s { color: #59636e; }
  body.light .shr-pdf-s.err { color: #bc4c00; }
  body.light .shr-pdf-p { background: #ffffff; border-color: #9ea7b3; }
  body.light .shr-pdf-p i { background: #0969da; }
  /* --- break timer (Ctrl+3 or the slide map): ZoomIt-style full-screen countdown; the ring empties, then a dashed orange ring counts the overtime --- */
  .tmr { position: fixed; inset: 0; width: 100%; height: 100%; max-width: none; max-height: none; margin: 0; padding: 0; border: 0; --c: #4493f8;
    background: #0d1117eb; -webkit-backdrop-filter: blur(14px); backdrop-filter: blur(14px); color: #f0f6fc; font-family: var(--sans); z-index: 20; }
  .tmr[open] { display: flex; flex-direction: column; }
  .tmr:focus { outline: none; }
  .tmr::backdrop { background: transparent; }
  .tmr.paused { --c: #9198a1; }
  .tmr.over { --c: #ffa657; }
  .tmr-body { flex: 1; min-height: 0; display: flex; flex-direction: column; align-items: center; justify-content: center; gap: 22px; padding: 0 24px calc(24px + var(--sb)); }
  .tmr-dial { position: relative; width: min(60vh, 86vw); aspect-ratio: 1; display: grid; place-items: center; container-type: inline-size; }
  .tmr-dial svg { position: absolute; inset: 0; width: 100%; height: 100%; transform: rotate(-90deg); }
  .tmr-dial circle { fill: none; stroke-width: 3; }
  .tmr-tr { stroke: #3d444d; }
  .tmr-dial .tmr-tr { fill: #0d1117; }
  .tmr-arc { stroke: var(--c); stroke-linecap: round; stroke-dasharray: 1 1; transition: stroke-dashoffset .25s linear, stroke .3s; }
  .tmr.over .tmr-arc { stroke-dasharray: .03 .02; }
  .tmr-c { position: relative; display: flex; flex-direction: column; align-items: center; gap: 3cqi; text-align: center; }
  .tmr-c p { margin: 0; }
  .tmr-k { font: 600 3.4cqi/1 var(--mono); letter-spacing: .18em; text-transform: uppercase; color: var(--c); }
  .tmr-n { font: 700 18cqi/1 var(--mono); font-variant-numeric: tabular-nums; white-space: pre; }
  .tmr.paused .tmr-n { opacity: .55; }
  @keyframes tmr-p { 50% { opacity: .5; } }
  .tmr.over .tmr-n { animation: tmr-p 1.2s ease-in-out infinite; }
  .tmr-s { font: 500 3.4cqi/1.2 var(--mono); color: #9198a1; letter-spacing: .04em; }
  .tmr-bar { display: flex; flex-wrap: wrap; justify-content: center; gap: 8px; }
  .tmr-b { min-width: 96px; font: 600 14px/1 var(--mono); color: #c9d1d9; background: #151b23; border: 1px solid #3d444d; border-radius: 8px; padding: 10px 16px; cursor: pointer; }
  .tmr-b:hover { color: #f0f6fc; border-color: #9198a1; }
  .tmr-b:focus-visible { outline: 3px solid #ab7df8; outline-offset: 2px; }
  .tmr-b[aria-pressed="false"] { color: #9198a1; border-style: dashed; text-decoration: line-through; }
  .tmr-hint { margin: 0; font: 500 12px/1.4 var(--mono); color: #9198a1; text-align: center; }
  @media (prefers-reduced-motion: reduce) { .tmr-arc { transition: none; } .tmr.over .tmr-n { animation: none; } }
  /* opening and closing ride a View Transition where the browser has one (skipped under reduced motion or animations
     off): the clock slides up into place from below while the title bar, controls and hint slide down into place
     over a fading backdrop, the live deck staying put (its own snapshot does not crossfade); closing reverses it */
  .tmr[open] { view-transition-name: cracktro-timer; }
  .tmr[open] .tmr-dial { view-transition-name: cracktro-timer-clock; }
  .tmr[open] > .smp-bar { view-transition-name: cracktro-timer-head; }
  .tmr[open] .tmr-bar { view-transition-name: cracktro-timer-controls; }
  .tmr[open] .tmr-hint { view-transition-name: cracktro-timer-hint; }
  @keyframes tmr-in { from { opacity: 0; } }
  @keyframes tmr-out { to { opacity: 0; } }
  @keyframes tmr-up { from { transform: translateY(100vh); } }
  @keyframes tmr-sink { to { transform: translateY(100vh); } }
  @keyframes tmr-down { from { transform: translateY(-80px); opacity: 0; } }
  @keyframes tmr-lift { to { transform: translateY(-80px); opacity: 0; } }
  ::view-transition-new(cracktro-timer):only-child { animation: tmr-in .5s ease-out both; }
  ::view-transition-old(cracktro-timer):only-child { animation: tmr-out .5s ease-in both; }
  ::view-transition-new(cracktro-timer-clock):only-child { animation: tmr-up .8s cubic-bezier(.26,.86,.44,.985) both; }
  ::view-transition-old(cracktro-timer-clock):only-child { animation: tmr-sink .8s cubic-bezier(.26,.86,.44,.985) both; }
  ::view-transition-new(cracktro-timer-head):only-child, ::view-transition-new(cracktro-timer-controls):only-child, ::view-transition-new(cracktro-timer-hint):only-child { animation: tmr-down .8s cubic-bezier(.26,.86,.44,.985) both; }
  ::view-transition-old(cracktro-timer-head):only-child, ::view-transition-old(cracktro-timer-controls):only-child, ::view-transition-old(cracktro-timer-hint):only-child { animation: tmr-lift .8s cubic-bezier(.26,.86,.44,.985) both; }
  html.tmr-vt::view-transition-old(root) { display: none; }
  html.tmr-vt::view-transition-new(root) { animation: none; }
  @media (prefers-reduced-motion: reduce) { html.tmr-vt::view-transition-group(*), html.tmr-vt::view-transition-old(*), html.tmr-vt::view-transition-new(*) { animation: none; } }
  body.light .tmr { --c: #0969da; background: #f6f8faf0; color: #1f2328; }
  body.light .tmr.paused { --c: #59636e; }
  body.light .tmr.over { --c: #bc4c00; }
  body.light .tmr-tr { stroke: #d1d9e0; }
  body.light .tmr-dial .tmr-tr { fill: #ffffff; }
  body.light .tmr-b { background: #ffffff; border-color: #9ea7b3; color: #1f2328; }
  body.light :is(.tmr-s, .tmr-hint) { color: #59636e; }
  /* --- kiosk lobby: a shared kiosk link waits for one click, the gesture that may start sound, fullscreen and the animations --- */
  .lby { position: fixed; inset: 0; z-index: 30; display: flex; flex-direction: column; align-items: center; justify-content: center; gap: 22px; padding: 24px;
    background: #0d1117e6; -webkit-backdrop-filter: blur(10px); backdrop-filter: blur(10px); color: #f0f6fc; text-align: center; font-family: var(--sans); }
  body.lobby :is(.dots, .arrows, .stp, .vnb, .snd, .fzb, .smb, .ntb, .ksb, .ccb, .vcb, .wzb, .shb, .tmb, .drb, .ink-pad, .tourp, .notes, .progress) { display: none !important; }
  body.lobby .stage * { animation-play-state: paused !important; }
  /* --- embed: one slide in an iframe, no chrome and no input (the stage is inert) --- */
  body.embed :is(.dots, .arrows, .stp, .vnb, .snd, .fzb, .smb, .ntb, .ksb, .ccb, .vcb, .wzb, .shb, .tmb, .tourp, .notes, .progress, .cc) { display: none !important; }
  /* a video recording (share dialog, Video tab) films the stage alone: no chrome, no pointer */
  body.rec :is(.dots, .arrows, .stp, .vnb, .snd, .fzb, .smb, .ntb, .ksb, .ccb, .vcb, .wzb, .shb, .drb, .pwb, .tmb, .ink-pad, .tourp, .notes, .progress, .evb-slot) { display: none !important; }
  body.rec, body.rec * { cursor: none !important; }
  body.rec .cc-box { bottom: 72px !important; }
  .lby-k { margin: 0; font: 600 14px/1 var(--mono); letter-spacing: .16em; text-transform: uppercase; color: #79c0ff; }
  .lby-t { margin: 0; max-width: 18ch; font-family: var(--display); font-size: clamp(36px, 6vw, 84px); line-height: 1.02; font-variation-settings: "wght" 700, "wdth" var(--wdth); }
  .lby-s { margin: 0; font: 500 15px/1.5 var(--mono); color: #9198a1; }
  .lby-go { display: flex; align-items: center; gap: 14px; margin-top: 8px; padding: 20px 40px 20px 32px; border: 0; border-radius: 999px; background: #f0f6fc; color: #0d1117; cursor: pointer;
    font: 700 clamp(22px, 2.4vw, 30px)/1 var(--sans); animation: lby-p 2s ease-out infinite; touch-action: manipulation; }
  .lby-go svg { width: 1.1em; height: 1.1em; display: block; }
  .lby-go:hover { background: #ffffff; }
  .lby-go:focus-visible { outline: 3px solid #ab7df8; outline-offset: 5px; }
  @keyframes lby-p { from { box-shadow: 0 0 0 0 #4493f899; } to { box-shadow: 0 0 0 30px #4493f800; } }
  @media (prefers-reduced-motion: reduce) { .lby-go { animation: none; } }
  .lby-x { padding: 6px; border: 0; background: none; color: #9198a1; font: 500 13px/1 var(--mono); text-decoration: underline; text-underline-offset: 3px; cursor: pointer; }
  .lby-x:hover { color: #f0f6fc; }
  /* keyboard manual (bottom of the map): game-style controls screen, a full keyboard then a card per group; keycaps are inert kbd */
  .smp-kg { display: grid; grid-template-columns: repeat(auto-fill, minmax(260px, 1fr)); gap: 10px; align-items: start; }
  .smp-kbd { grid-column: 1 / -1; padding: 14px 12px 10px; border: 1px solid #3d444d; border-radius: 8px;
    background: radial-gradient(ellipse at 50% 55%, #4493f824, transparent 70%), #151b23; }
  .smp-kbw { overflow-x: auto; }
  .smp-kbd svg { display: block; width: 100%; min-width: 680px; height: auto; font-family: var(--mono); }
  .kb-k .kb-sk { fill: #0d1117; stroke: #3d444d; }
  .kb-k .kb-top { fill: #212830; stroke: #3d444d; }
  .kb-l { font-size: 10px; font-weight: 600; fill: #9198a1; text-anchor: middle; dominant-baseline: middle; pointer-events: none; }
  .kb-t { font-size: 7.5px; font-weight: 600; letter-spacing: .06em; text-transform: uppercase; fill: var(--c); text-anchor: middle; dominant-baseline: middle; pointer-events: none; }
  .kb-k.on { cursor: help; }
  .kb-k.on .kb-sk { fill: #0d419d; stroke: var(--c); }
  .kb-k.on .kb-top { fill: #1b2a40; stroke: var(--c); }
  .kb-k.on .kb-l { fill: #f0f6fc; font-size: 11px; }
  .kb-k.mod .kb-top { stroke-dasharray: 4 3; }
  .kb-k.hot .kb-top { fill: #4493f8; }
  .kb-k.hot .kb-l, .kb-k.hot .kb-t { fill: #0d1117; }
  .kb-arc { cursor: help; }
  .kb-arc path { fill: none; stroke: var(--c); stroke-width: 2.5; stroke-linecap: round; opacity: .7; filter: drop-shadow(0 0 3px #0d1117); }
  .kb-arc.seq path { stroke-dasharray: 2 6; }
  .kb-arc circle { fill: var(--c); stroke: #0d1117; stroke-width: 2; }
  .kb-arc.hot path { opacity: 1; stroke-width: 4; stroke: #cae8ff; }
  .kb-arcs:has(.hot) .kb-arc:not(.hot) { opacity: .2; }
  .smp-kcap { margin: 8px 0 0; min-height: 1.4em; text-align: center; font: 500 12px/1.4 var(--sans); color: #c9d1d9; }
  .smp-kb { padding: 10px 12px; border: 1px solid #3d444d; border-top: 3px solid var(--c); border-radius: 8px; background: #151b23; }
  .smp-kb h4 { margin: 0 0 8px; font: 600 12px/1 var(--mono); letter-spacing: .08em; text-transform: uppercase; color: var(--c); }
  .smp-kb dl { margin: 0; display: grid; grid-template-columns: auto 1fr; gap: 7px 12px; align-items: center; }
  .smp-kb dl > div { display: contents; }
  .smp-kb dt { display: flex; flex-wrap: wrap; gap: 4px; }
  .smp-kb dd { margin: 0; font: 500 12px/1.35 var(--sans); color: #c9d1d9; }
  .smp-kc { display: inline-flex; align-items: center; gap: 2px; }
  .smp-kc i { font: 600 10px/1 var(--mono); font-style: normal; color: #9198a1; }
  .smp-keys kbd { display: inline-flex; align-items: center; justify-content: center; min-width: 24px; height: 24px; padding: 0 6px; box-sizing: border-box;
    font: 600 11px/1 var(--mono); color: #f0f6fc; background: linear-gradient(#2a313c, #1f2630); border: 1px solid #3d444d; border-bottom: 3px solid #0d1117;
    border-radius: 5px; box-shadow: 0 1px 0 #ffffff14 inset; white-space: nowrap; }
  /* touch gestures card: a phone loops each gesture in a 2 s slot (12 s cycle); pointing at a row plays only that gesture */
  .smp-ph { grid-column: 1 / -1; display: flex; flex-wrap: wrap; align-items: center; justify-content: center; gap: 10px 32px; padding: 14px 16px;
    border: 1px solid #3d444d; border-radius: 8px; background: radial-gradient(ellipse at 30% 50%, #4493f824, transparent 60%), #151b23; }
  .smp-ph svg { width: 280px; max-width: 100%; height: auto; flex: none; font-family: var(--mono); }
  .ph-body { fill: #212830; stroke: #3d444d; stroke-width: 2; }
  .ph-scr { fill: #0d1117; }
  .ph-sl { fill: #151b23; stroke: var(--c); stroke-width: 1.5; }
  .ph-tl { fill: #f0f6fc; }
  .ph-tile { fill: #212830; stroke: #3d444d; }
  .ph-dock { fill: #212830; }
  .ph-tr { fill: none; stroke: var(--c); stroke-width: 2; stroke-dasharray: 3 4; stroke-linecap: round; opacity: .7; }
  .ph-f { fill: #f0f6fcd9; stroke: var(--c); stroke-width: 2; animation: 2s ease-in-out infinite both; animation-delay: calc(var(--i) * 2s); }
  .ph-lb { font-size: 11px; font-weight: 600; letter-spacing: .06em; text-transform: uppercase; fill: var(--c); text-anchor: middle; }
  .ph-g { opacity: 0; animation: ph-slot 12s linear infinite both; animation-delay: calc(var(--i) * 2s); }
  @keyframes ph-slot { 0% { opacity: 0; } 1.5%, 15% { opacity: 1; } 16.6%, 100% { opacity: 0; } }
  @keyframes ph-l { 0%, 15% { transform: translateX(0); } 75%, 100% { transform: translateX(-140px); } }
  @keyframes ph-r { 0%, 15% { transform: translateX(0); } 75%, 100% { transform: translateX(140px); } }
  @keyframes ph-u { 0%, 15% { transform: translateY(0); } 75%, 100% { transform: translateY(-88px); } }
  @keyframes ph-d { 0%, 15% { transform: translateY(0); } 75%, 100% { transform: translateY(88px); } }
  @keyframes ph-tap { 0%, 30% { transform: scale(1); } 45% { transform: scale(.65); } 60%, 100% { transform: scale(1); } }
  @keyframes ph-ring { 0%, 40% { transform: scale(.7); opacity: 0; } 45% { opacity: .9; } 90%, 100% { transform: scale(2); opacity: 0; } }
  @keyframes ph-p1 { 0%, 15% { transform: translate(0, 0); } 75%, 100% { transform: translate(34px, 22px); } }
  @keyframes ph-p2 { 0%, 15% { transform: translate(0, 0); } 75%, 100% { transform: translate(-34px, -22px); } }
  .ph-tapf, .ph-ring { transform-box: fill-box; transform-origin: center; }
  .ph-ring { fill: none; stroke: var(--c); stroke-width: 2; animation: ph-ring 2s ease-out infinite both; animation-delay: calc(var(--i) * 2s); }
  .smp-ph.solo .ph-g { animation: none; opacity: 0; }
  .smp-ph.solo .ph-g.on { opacity: 1; }
  .smp-ph.solo .ph-g.on :is(.ph-f, .ph-ring) { animation-delay: 0s; }
  .smp-ph dl { margin: 0; display: grid; grid-template-columns: auto 1fr; gap: 7px 12px; align-items: center; min-width: 240px; }
  .smp-ph dl > div { display: contents; cursor: help; }
  .smp-ph dt { font: 600 11px/1 var(--mono); color: #f0f6fc; padding: 6px 8px; border: 1px solid #3d444d; border-radius: 999px; background: #212830; white-space: nowrap; }
  .smp-ph dd { margin: 0; font: 500 12px/1.35 var(--sans); color: #c9d1d9; }
  .smp-ph dl > div.on dt { color: #0d1117; background: var(--c); border-color: var(--c); }
  @media (prefers-reduced-motion: reduce) { .ph-g, .ph-f, .ph-ring { animation: none !important; } .smp-ph:not(.solo) .ph-g[data-i="0"] { opacity: 1; } }
  body.light .smp-ph { background: radial-gradient(ellipse at 30% 50%, #4493f81f, transparent 60%), #ffffff; border-color: #9ea7b3; }
  body.light .ph-body { fill: #d1d9e0; stroke: #9ea7b3; }
  body.light .ph-dock, body.light .ph-tile { fill: #30363d; }
  body.light .smp-ph dt { color: #1f2328; background: #f6f8fa; border-color: #9ea7b3; }
  body.light .smp-ph dd { color: #1f2328; }
  body.light .smp-ph dl > div.on dt { color: #ffffff; background: #0969da; border-color: #0969da; }
  @media (max-width: 640px) { .smp-kg { grid-template-columns: minmax(0, 1fr); } }
  body.light .smp-kb { background: #ffffff; border-color: #9ea7b3; border-top-color: var(--c); }
  body.light .smp-kbd { background: radial-gradient(ellipse at 50% 55%, #4493f81f, transparent 70%), #ffffff; border-color: #9ea7b3; }
  body.light .kb-k .kb-sk { fill: #d1d9e0; stroke: #9ea7b3; }
  body.light .kb-k .kb-top { fill: #f6f8fa; stroke: #9ea7b3; }
  body.light .kb-l { fill: #59636e; }
  body.light .kb-k.on .kb-sk { fill: #0969da; stroke: #0969da; }
  body.light .kb-k.on .kb-top { fill: #ddf4ff; stroke: #0969da; }
  body.light .kb-k.on .kb-l { fill: #1f2328; }
  body.light .kb-t, body.light .kb-arc circle { fill: #0969da; }
  body.light .kb-arc path { stroke: #0969da; filter: drop-shadow(0 0 2px #ffffff); }
  body.light .kb-arc circle { stroke: #ffffff; }
  body.light .kb-k.hot .kb-top { fill: #0969da; }
  body.light .kb-k.hot .kb-l, body.light .kb-k.hot .kb-t { fill: #ffffff; }
  body.light .kb-arc.hot path { stroke: #0550ae; }
  body.light .smp-kcap { color: #1f2328; }
  body.light .smp-kb dd { color: #1f2328; }
  body.light .smp-kb h4 { color: #0969da; }
  body.light .smp-keys kbd { color: #1f2328; background: linear-gradient(#ffffff, #eaeef2); border-color: #9ea7b3; border-bottom-color: #818b98; box-shadow: none; }
  body.light .smp-db, body.light .smp-d input { background: #ffffff; border-color: #9ea7b3; color: #1f2328; }
  body.light .smp-db.go { background: #0969da; border-color: #0969da; color: #ffffff; }
  body.light .smp.design .smp-t[aria-pressed="true"] { border-color: #0969da; background: #0969da14; }
  body.light .smp.design .smp-t[aria-pressed="true"]::before { background: #0969da; border-color: #0969da; color: #ffffff; }
  /* during a tour the dots and band-header tiles keep only its slides; the pill (top right) names the tour */
  .dots .drow.out, .dots button.out { display: none; }
  .bh-row li.out { opacity: .3; }
  .tourp { position: fixed; top: 12px; right: calc(24px + var(--sr)); display: none; z-index: 5; font: 600 13px/1 var(--mono); }
  body.touring .tourp { display: flex; }
  /* after a jump out of a tour the pill stays as a way back (B), dashed so it reads as a return point, not the tour */
  body.tour-ret .tourp { display: flex; }
  body.tour-ret .tourp button { border-style: dashed; }
  .tourp button { border: 1px solid #3d444d; background: #151b23cc; color: #9198a1; cursor: pointer; font: inherit; transition: color .2s, border-color .2s; }
  .tourp button:hover { color: #f0f6fc; border-color: #9198a1; }
  .tourp-b { display: flex; align-items: center; gap: 10px; min-width: 0; max-width: min(60vw, 560px); padding: 9px 12px; border-radius: 8px 0 0 8px; }
  .tourp-b i { font-style: normal; font-size: 11px; letter-spacing: .12em; text-transform: uppercase; color: #4493f8; }
  .tourp-t { min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; color: #f0f6fc; font-family: var(--sans); font-size: 14px; }
  .tourp-x { padding: 0 12px; border-left: 0 !important; border-radius: 0 8px 8px 0; font-size: 18px !important; }
  body.light .tourp button { border-color: #9ea7b3; background: #e6eaefcc; color: #424a53; }
  body.light .tourp-t { color: #1f2328; }
  body.light .tourp-b i { color: #0969da; }
  /* --- phone dialog: phone(cfg) shows one user message in a full-screen phone (GitHub app chat) --- */
  .awd { position: fixed; inset: 0; z-index: 1000; display: grid; place-items: center; overflow: hidden; background: #010409eb; -webkit-backdrop-filter: blur(16px); backdrop-filter: blur(16px); opacity: 0; pointer-events: none; transition: opacity .45s ease; }
  .awd.on { opacity: 1; pointer-events: auto; }
  /* backdrop: a Copilot-blue glow behind the phone over a dot grid fading to the edges; both swell in as the dialog opens */
  .awd::before, .awd::after { content: ""; position: absolute; inset: 0; transition: transform 1s cubic-bezier(.16,1,.3,1), opacity .8s ease; }
  .awd::before { background: radial-gradient(ellipse 60% 75% at 50% 45%, #1f6feb66, #8957e526 50%, transparent 80%); transform: scale(.6); opacity: 0; }
  .awd::after { background: radial-gradient(#4493f859 1.3px, transparent 2px) 50% 50% / 28px 28px; mask: radial-gradient(ellipse 85% 85% at 50% 50%, #000 25%, transparent 85%); transform: scale(1.15); opacity: 0; }
  .awd.on::before, .awd.on::after { transform: none; opacity: 1; }
  .awd-ph { position: relative; display: flex; flex-direction: column; height: min(94vh, 980px); aspect-ratio: 9 / 16; max-width: 94vw; background: #0d1117; border: 10px solid #1c1c1e; border-radius: 46px; box-shadow: 0 0 0 2px #3d444d, 0 0 90px 10px #1f6feb40, 0 40px 120px #000c; font: 400 clamp(15px, 2vh, 19px)/1.5 var(--sans); color: #f0f6fc; z-index: 1; transform: translateY(calc(-50vh - 60%)); transition: transform .4s cubic-bezier(.55,0,.75,.2); }
  .awd-ph::before, .awd-ph::after { content: ""; position: absolute; width: 4px; border-radius: 2px; background: #3d444d; }
  .awd-ph::before { right: -16px; top: 22%; height: 9%; }
  .awd-ph::after { left: -16px; top: 16%; height: 16%; background: linear-gradient(#3d444d 0 42%, transparent 0 58%, #3d444d 0); }
  .awd-st { display: flex; justify-content: space-between; align-items: center; padding: 8px 26px 2px; font-size: .75em; font-weight: 600; }
  .awd-di { width: 84px; height: 24px; border-radius: 14px; background: #000; }
  .awd-sig { font-size: .8em; letter-spacing: .1em; }
  .awd-home { position: absolute; left: 33%; right: 33%; bottom: 7px; height: 4px; border-radius: 2px; background: #f0f6fc; pointer-events: none; }
  .awd.on .awd-ph { transform: none; transition: transform .75s cubic-bezier(.22,1.25,.36,1) .05s; }
  @media (prefers-reduced-motion: reduce) { .awd::before, .awd::after, .awd-ph, .awd.on .awd-ph { transform: none; transition: opacity .2s; } }
  .awd-nav { display: flex; align-items: center; gap: 10px; padding: 10px 16px; border-bottom: 1px solid #262c36; font-size: .9em; }
  .awd-bk { color: #4493f8; font-size: 1.3em; line-height: 1; }
  .awd-tt { flex: 1; min-width: 0; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; } .awd-tt small { color: #9198a1; font-size: .85em; }
  .awd-x { all: unset; color: #4493f8; font-weight: 600; cursor: pointer; }
  .awd-x:focus-visible, .awd-chat:focus-visible { outline: 2px solid #4493f8; outline-offset: 2px; }
  .awd-chat { flex: 1; overflow-y: auto; padding: 14px 12px 24px; border-radius: 0 0 36px 36px; display: flex; flex-direction: column; gap: 14px; scrollbar-width: thin; }
  .awd-me { background: #1f6feb; color: #fff; padding: 12px 16px; border-radius: 18px 18px 6px 18px; white-space: pre-wrap; overflow-wrap: anywhere; }
  .awd-chip { display: inline-block; margin: 0 6px 4px 0; padding: 1px 8px; border-radius: 8px; background: #ffffff2e; font: 600 .8em var(--mono); }
  .awd-bot { display: flex; gap: 10px; align-items: center; color: #9198a1; font-size: .85em; } .awd-bot b { color: #f0f6fc; } .awd-bot p { margin: 0; }
  .awd-av { flex: none; width: 26px; height: 26px; border-radius: 50%; display: grid; place-items: center; background: #8957e5; color: #fff; }
  /* Public sources use stage units on slides and native text sizes in the dialog, notes and reader. */
  .cr-bib-footer { position: absolute; z-index: 5; right: 7%; bottom: 7%; max-width: 72%;
    display: flex; justify-content: end; gap: 12px; overflow-x: auto; }
  .cr-cite { color: light-dark(#0550ae, #79c0ff); background: light-dark(#fff, #151b23);
    padding: .28em .55em; border: 1px solid currentColor; border-radius: .45em;
    font: 600 ${W * .013}px/1.2 var(--sans); white-space: nowrap; }
  .cr-bib-footer .cr-cite { font-size: ${W * .015}px; }
  :not(.cr-bib-footer) > .cr-cite { margin-left: .35em; vertical-align: baseline; padding: .1em .3em; }
  .cr-cite:hover, .cr-cite:focus-visible { text-decoration: underline; outline: 3px solid currentColor; outline-offset: -4px; }
  .cr-bib-item { overflow-wrap: anywhere; white-space: normal; line-height: 1.45; text-align: start; }
  .cr-bib-item + .cr-bib-item { margin-top: .7em; padding-top: .7em; border-top: 1px solid currentColor; }
  .cr-bib-item strong { font-size: 1.12em; }
  .cr-bib-item a { color: light-dark(#0550ae, #79c0ff); text-decoration: underline; }
  .cr-bib-list h2 { margin: .85em 0 .4em; font-size: 1.1em; }
  .cr-bib-back, .cr-bib-use { margin-top: .4em; }
  .cr-bib-use { padding-left: .65em; border-left: .15em solid currentColor; }
  .cr-bib-copy button { margin: .4em .6em 0 0; font: inherit; color: inherit; background: transparent;
    padding: .15em .45em; border: 1px solid currentColor; border-radius: .3em; }
  .cr-bib-copy textarea { width: 100%; font: inherit; padding: .4em; }
  .slide.cr-bib-page { display: grid; grid-template-rows: auto minmax(0, 1fr); padding: 5%; gap: 2%;
    color-scheme: light; color: #1f2328; background: #fff; visibility: visible; }
  .slide.cr-bib-page h2 { font: 700 ${W * .03}px/1.2 var(--sans); margin: 0; }
  .slide.cr-bib-page .cr-bib-index { font-size: ${W * .013}px; }
  .slide.cr-bib-auto { display: grid; grid-template-rows: auto minmax(0, 1fr); gap: ${H * .022}px;
    padding: ${H * .055}px ${W * .047}px ${H * .09}px; color: light-dark(#1f2328, #f0f6fc); }
  .cr-bib-auto > header { display: flex; align-items: center; gap: ${W * .016}px; }
  .cr-bib-auto > header h2 { margin: 0; font: 700 ${W * .042}px/1.05 var(--display); }
  .slide.cr-bib-auto [data-bibliography-index] { max-height: none; }
  .slide.cr-bib-auto .cr-bib-index { font-size: ${W / 60}px; }
  .evd .cr-bib-item { font-size: var(--evd-text-size); color-scheme: dark; }
  .notes .cr-bib-item, .prv-notes .cr-bib-item { color-scheme: dark; }
  .slide [data-bibliography-index] { min-height: 0; min-width: 0; max-height: ${H * .72}px; display: grid; grid-template-rows: minmax(0, 1fr); }
  .slide [data-bibliography-downloads] { display: inline-flex; align-items: center; gap: .4em; font: 600 ${W * .016}px/1 var(--mono); }
  .cr-bib-download { display: inline-flex; align-items: center; gap: .35em; padding: .45em .6em; border: 1px solid currentColor;
    border-radius: .4em; color: inherit; text-decoration: none; white-space: nowrap; }
  .cr-bib-download svg { width: 1em; height: 1em; }
  .cr-bib-download:hover { text-decoration: underline; }
  .slide .cr-bib-index { font: 400 ${W * .013}px/1.4 var(--sans); display: flex; flex-direction: column; min-height: 0; }
  .cr-bib-controls { display: flex; align-items: center; flex-wrap: wrap; gap: .75em; margin-bottom: .65em; }
  .cr-bib-controls input { min-width: 0; flex: 1 1 12em; padding: .4em .7em; border: 1px solid currentColor; border-radius: .4em;
    color: inherit; background: transparent; font: inherit; }
  .cr-bib-controls input::placeholder { color: inherit; }
  .cr-bib-controls select { color: inherit; background: light-dark(#fff, #151b23); font: inherit; max-width: 100%; padding: .4em; border-radius: .4em; }
  .cr-bib-dialog { color-scheme: dark; font-size: var(--evd-text-size); }
  body.light .cr-bib-dialog, body.light .cr-bib-dialog .cr-bib-item { color-scheme: light; background: #fff; color: #1f2328; }
  .cr-bib-dialog .cr-bib-results { max-height: 60dvh; overflow-y: auto; overscroll-behavior: contain; padding: .2em .6em .2em .2em; }
  .cr-bib-embed { position: fixed; right: 8px; top: 8px; z-index: 6; color: #f0f6fc; background: #151b23;
    font: 600 14px/1.4 var(--sans); border: 1px solid #79c0ff; border-radius: .5em; padding: .4em .75em; }
  .slide .cr-bib-results { overflow-y: auto; overscroll-behavior: contain; padding-right: .6em; touch-action: pan-y; }
  .slide .cr-bib-results.pair { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 1.5em; }
  .slide .cr-bib-results.pair .cr-bib-item { margin: 0; padding: 0; border: 0; }
  @media (max-width: 720px) {
    .slide .cr-bib-results.pair { display: block; }
    .slide .cr-bib-results.pair .cr-bib-item + .cr-bib-item { margin-top: .7em; }
    .slide .cr-bib-index { font-size: ${W * .033}px; }
    .slide .cr-bib-controls { flex-wrap: nowrap; margin-bottom: .25em; }
    .cr-bib-controls input { padding: .2em .4em; }
    .cr-bib-footer .cr-cite { font-size: ${W * .031}px; }
    .slide :not(.cr-bib-footer) > .cr-cite { font-size: ${W * .025}px; }
  }
  :is(.cr-bib-index, [data-bibliography-downloads]) :focus-visible { outline: 3px solid currentColor; outline-offset: 2px; }
  .cracktro-reader .cr-bib-item a { color: inherit; }
  @media print {
    .cr-bib-controls, .cr-bib-copy, .slide [data-bibliography-downloads] { display: none; }
    .cr-bib-item { break-inside: avoid; }
  }
  /* --- show evidence: an in-slide button (stage px) opens a bundled excerpt over the held slide --- */
  .evb { display: inline-grid; place-items: center; width: 36px; height: 36px; padding: 0; color: #8b949e; opacity: .55;
    background: transparent; border: 1px solid #30363d; border-radius: 8px; cursor: pointer; pointer-events: auto; transition: opacity .2s, color .2s, background .2s, border-color .2s, box-shadow .3s; }
  .evb svg { width: 20px; height: 20px; flex: none; }
  .evb:hover, .evb:focus-visible, .evb.cue { opacity: 1; color: #79c0ff; background: #4493f826; border-color: #4493f8; box-shadow: 0 0 18px #4493f866; }
  .evb:focus-visible { outline: 4px solid #ab7df8; outline-offset: 4px; }
  .evb.evb-slot { position: absolute; right: 110px; top: 76px; z-index: 5; display: inline-flex; align-items: center; gap: 10px;
    width: auto; height: auto; min-height: 48px; padding: 8px 18px; border: 2px solid #58a6ff; border-radius: 999px; opacity: 1;
    background: #14345c; color: #f0f6fc; box-shadow: 0 4px 14px #0006; font: 650 22px/1.2 var(--sans); white-space: nowrap; }
  .evb.evb-slot svg { width: 24px; height: 24px; color: #a5d6ff; }
  .evb.evb-slot:is(:hover, :focus-visible, .cue) { color: #fff; background: #1c497d; border-color: #a5d6ff; box-shadow: 0 4px 18px #0008; }
  .evb-slot.evb-low { top: 150px; }
  body.evd-hold .slide.active, body.evd-hold .slide.active * { animation-play-state: paused !important; }
  .evd { width: min(1180px, calc(100% - 32px)); max-height: calc(100% - 32px); padding: 0; border: 2px solid #4493f8; border-radius: 16px; background: #0d1117; color: #f0f6fc;
    --evd-text-size: clamp(16px, 1.45vw, 23px); font-family: var(--sans); overflow-y: auto; box-shadow: 0 24px 80px #000c; }
  .evd::backdrop { background: #0d1117b3; -webkit-backdrop-filter: blur(6px); backdrop-filter: blur(6px); }
  /* the panel slides up while the backdrop fades in; .evd-out slides it back down and fades the backdrop out before it closes */
  .evd[open] { animation: evd-up .6s cubic-bezier(.16,1,.3,1) both; }
  .evd[open]::backdrop { animation: evd-fade .45s ease-out both; }
  .evd.evd-out { animation: evd-down .3s cubic-bezier(.5,0,.75,0) both; }
  .evd.evd-out::backdrop { animation: evd-fade .3s ease-in reverse both; }
  @keyframes evd-up { from { opacity: 0; transform: translateY(18vh); } }
  @keyframes evd-down { to { opacity: 0; transform: translateY(18vh); } }
  @keyframes evd-fade { from { opacity: 0; } }
  html.motion-off .evd, html.motion-off .evd::backdrop { animation: none !important; }
  @media (prefers-reduced-motion: reduce) { .evd, .evd::backdrop { animation: none !important; } }
  /* a flow node's tooltip: a narrower panel with the title and its explanation */
  .evd.evd-tip { width: min(720px, calc(100% - 32px)); }
  .evd.evd-tip[open] { display: flex; flex-direction: column; overflow: hidden; }
  .evd-tip .evd-b { min-height: 0; }
  .evd-tip .evd-bar { flex: none; }
  .evd-tip .evd-note { white-space: pre-line; overflow-wrap: anywhere; }
  .evd-d { min-height: 0; overflow-y: auto; overscroll-behavior: contain; }
  .evd-d:focus-visible { outline: 3px solid #ab7df8; outline-offset: 2px; }
  .evd-d, .evd-steps { display: flex; flex-direction: column; gap: clamp(10px, 1.6vh, 18px); }
  .evd-d > * { flex-shrink: 0; }
  .evd-step > .evd-math { margin-top: .45em; }
  /* the math behind a number: native MathML, one display formula per line */
  .evd-math { display: grid; gap: .5em; padding: .6em .8em; border: 1px solid #30363d; border-radius: 12px; background: #151b23; overflow-x: auto; color: #f0f6fc; font-size: var(--evd-text-size); }
  .evd-math math { margin: 0; font-family: var(--mono); }
  .evd-math mi { text-transform: none; }
  .evd-math mn { color: #79c0ff; }
  .evb-math svg { stroke-width: 2.4; }
  /* a flow node's panel is headed by a copy of the node, shown lit and still */
  .evd-t.evd-tn { display: flex; align-items: center; gap: .45em; }
  .evd-node { flex: none; height: 2.6em; overflow: visible; }
  .evd-node > g { opacity: 1; animation: none; transform: none; transition: none; }
  .evd-b { display: flex; flex-direction: column; gap: clamp(10px, 1.6vh, 18px); padding: clamp(16px, 2.4vh, 28px) clamp(18px, 2.4vw, 36px); }
  .evd-bar { display: flex; align-items: center; gap: 12px; }
  .evd-bar > .evd-t { flex: 1; min-width: 0; }
  .evd-k { flex: 1; margin: 0; font: 600 clamp(13px, 1.1vw, 17px)/1 var(--mono); letter-spacing: .12em; text-transform: uppercase; color: #79c0ff; }
  .evd-t { margin: 0; font: 700 clamp(24px, 2.6vw, 40px)/1.15 var(--sans); }
  .evd-f { margin: 0; font: 500 clamp(14px, 1.2vw, 19px)/1.3 var(--mono); color: #9198a1; overflow-wrap: anywhere; }
  .evd-code { margin: 0; padding: clamp(10px, 1.4vh, 16px) 0; border: 1px solid #3d444d; border-radius: 10px; background: #010409; overflow-x: auto;
    font: 500 clamp(17px, 1.75vw, 28px)/1.5 var(--mono); }
  .evd-code:focus-visible { outline: 3px solid #ab7df8; outline-offset: 2px; }
  .evd-l { display: grid; grid-template-columns: 4.2ch 2ch auto; padding-right: 1.5ch; white-space: pre; color: #c9d1d9; border-left: 6px solid transparent; }
  .evd-n { text-align: right; padding-right: 1ch; color: #6e7681; user-select: none; }
  .evd-m { color: #79c0ff; user-select: none; }
  mark.evd-l { background: #4493f829; border-left-color: #4493f8; color: #f0f6fc; font-weight: 700; }
  mark.evd-l .evd-n { color: #79c0ff; }
  .evd-md { font: 500 clamp(15px, 1.4vw, 23px)/1.5 var(--sans); background: #0d1117; }
  .evd-md .evd-l { white-space: pre-wrap; }
  .evd-md .evd-n { font: 500 .8em/1.9 var(--mono); }
  .evd-md code { padding: 0 .3em; border-radius: 6px; background: #6e768166; font: .9em var(--mono); }
  .evd-h1, .evd-h2 { font-size: 1.2em; font-weight: 700; }
  .evd-h3, .evd-h4 { font-weight: 700; }
  .evd-q { color: #9198a1; }
  .evd-o { display: inline-block; margin-right: 1ch; padding: .15em .7em; border-radius: 999px; background: #8957e5; color: #fff; font-weight: 700; }
  .evd-gen { display: flex; flex-direction: column; gap: clamp(8px, 1.2vh, 14px); padding-top: clamp(10px, 1.6vh, 18px); border-top: 1px solid #3d444d; }
  .evd-gen .evd-code { font-size: clamp(14px, 1.3vw, 21px); }
  .evd-note { margin: 0; font: 500 var(--evd-text-size)/1.4 var(--sans); color: #c9d1d9; }
  .evd-inline-code { padding: .08em .25em; border-radius: 4px; background: #ffffff14; color: #f0f6fc; font: 600 .9em var(--mono); }
  .evd-src { align-self: flex-start; font: 600 clamp(14px, 1.2vw, 19px)/1.3 var(--mono); color: #79c0ff; text-underline-offset: 4px; }
  .evd-src:focus-visible, .evd .fz-x:focus-visible { outline: 3px solid #ab7df8; outline-offset: 3px; }
  @media (prefers-reduced-motion: reduce) { *, *::before, *::after { animation-duration: .001s !important; animation-iteration-count: 1 !important; } }
  /* animations off (Q): on top of the reduced-motion rules, staggered entrances and transitions finish at once */
  html.motion-off *, html.motion-off *::before, html.motion-off *::after { animation-delay: 0s !important; transition-duration: .001s !important; transition-delay: 0s !important; scroll-behavior: auto !important; }
  /* agentic workflow flows (CracktroDeck.aw): lanes, wires, pills, task nodes and output boxes; a lit node or box has .on and --c */
  .fm-lane { fill: #ffffff0d; }
  .fm-lane-t { fill: #9198a1; font: 600 20px var(--mono); letter-spacing: .2em; text-anchor: middle; }
  .fm-div { stroke: #ffffff1a; stroke-width: 1; }
  .fm-wire { fill: none; stroke-width: 2; opacity: .55; transition: opacity .4s; }
  .fm-wire.p { stroke: #ab7df8; } .fm-wire.b { stroke: #4493f8; }
  .fm-pill rect { fill: #0d1117; stroke: #ab7df8; stroke-width: 2; filter: drop-shadow(0 0 10px #8957e566); transition: all .4s; }
  .fm-pill.b rect { stroke: #4493f8; filter: drop-shadow(0 0 10px #1f6feb66); }
  .fm-pill text { fill: #f0f6fc; font: 600 22px var(--sans); text-anchor: middle; }
  .fm-task, .fm-sched, .fm-maint { transition: opacity .4s; }
  .fm-task { opacity: .45; } .fm-task.on { opacity: 1; }
  .fm-task.on rect, .fm-sched.on rect { stroke: var(--c); fill: #161b22; filter: drop-shadow(0 0 18px var(--c)); }
  .fm-maint.on circle { filter: drop-shadow(0 0 18px #4493f8); }
  .fm-out rect { fill: light-dark(#f6f8fa, #0d1117); stroke: #9198a1; stroke-width: 2; }
  .fm-out { --fm-out-ink: light-dark(#1f2328, #f0f6fc); opacity: .35; transform-box: fill-box; transform-origin: center; transition: opacity .3s; }
  .fm-out.on { opacity: 1; animation: fm-pop .5s cubic-bezier(.3,1.6,.4,1); }
  .fm-out.on rect { stroke: var(--c); filter: drop-shadow(0 0 14px var(--c)); }
  .fm-pill.g rect { stroke: #9198a1; filter: none; }
  .fm-dot { filter: drop-shadow(0 0 8px currentColor); opacity: 0; }
  .fm-wire.hot { opacity: 1; stroke-width: 3; }
  .mra-l { font: 600 21px var(--sans); fill: #ab7df8; opacity: .55; transition: opacity .4s; }
  .mra-l.b { fill: #79c0ff; }
  .fm-wire.hot + .mra-l { opacity: 1; }
  .mra-lane { transition: fill .4s; } .mra-lane.on { fill: #f0f6fc; }
  @keyframes fm-pop { from { transform: scale(.4); } }
  /* a node with a tooltip or evidence (aw.agent/person/box { tooltip } or { evidence }) is a button that opens the evidence panel */
  /* hover lifts and lights the node so it reads as clickable; the open node stays lifted */
  .fm-tooltip { transform-box: fill-box; transform-origin: center; transition: opacity .3s, transform .18s ease-out; }
  .slide.active .fm-tooltip { pointer-events: auto; cursor: pointer; }
  .fm-tooltip:is(:hover, :focus-visible, .awi-on) { opacity: 1; transform: scale(1.08); }
  .fm-tooltip:is(:hover, :focus-visible, .awi-on) :is(rect, circle):not(.fm-halo) { filter: drop-shadow(0 0 16px #79c0ff) brightness(1.15); }
  /* the halo: a soft ring behind the node, hidden until hover or focus (and while its panel is open), then it breathes */
  g.fm-tooltip > .fm-halo.fm-halo { fill: #79c0ff14; stroke: #79c0ff; stroke-width: 3; opacity: 0; filter: drop-shadow(0 0 12px #79c0ff); transition: opacity .18s ease-out; }
  g.fm-tooltip:is(:hover, :focus-visible, .awi-on) > .fm-halo.fm-halo { opacity: 1; animation: fm-halo 1.6s ease-in-out infinite; }
  g.fm-evidence > .fm-halo.fm-halo { stroke-dasharray: 10 7; }
  @keyframes fm-halo { 50% { stroke-opacity: .4; fill-opacity: .5; } }
  .fm-tooltip:active { transform: scale(1.02); transition-duration: .06s; }
  .fm-tooltip:focus { outline: none; }
  .fm-tooltip:focus-visible { outline: 3px solid #ab7df8; outline-offset: 6px; border-radius: 12px; }
  @media (prefers-reduced-motion: reduce) { .fm-tooltip:is(:hover, :focus-visible, .awi-on, :active) { transform: none; transition: none; } g.fm-tooltip > .fm-halo.fm-halo { animation: none; } }
  /* concept slides (CracktroDeck.aw.concept): neutral problem line, green answer line(s), one live visual; light bands via body.light */
  .cn-copy h2 { margin: 0; letter-spacing: -.02em; }
  .cn-stop { color: #f0f6fc; } .cn-go { color: #3fb950; }
  .cn-split .cn-copy { position: absolute; left: 110px; top: 150px; width: 860px; }
  .cn-split .cn-copy h2 { font-variation-settings: "wght" 560, "wdth" var(--wdth); }
  .cn-split .cn-stop { margin-top: 30px; font-size: 80px; line-height: 1.04; }
  .cn-split .cn-go { margin-top: 44px; font-size: 100px; line-height: 1.02; }
  .cn-split .cn-vis { position: absolute; left: 1050px; top: 110px; width: 770px; height: 770px; border-radius: 36px; overflow: hidden;
    box-shadow: 0 30px 120px #0008, 0 0 0 1px #ffffff14; }
  .cn-center { display: grid; place-items: center; }
  .cn-center .cn-copy { position: absolute; left: 160px; right: 160px; top: 150px; text-align: center; }
  .cn-center .cn-copy h2 { font-variation-settings: "wght" 520, "wdth" var(--wdth); }
  .cn-center .cn-stop { margin-top: 26px; font-size: 76px; line-height: 1.1; }
  .cn-center .cn-go { font-size: 112px; line-height: 1.04; }
  .cn-center .cn-vis { margin: 64px 0 60px; }
  .cn-tiles { display: grid; grid-template: repeat(var(--n), 1fr) / repeat(var(--n), 1fr); }
  .cn-tile { display: grid; place-items: center; transition: background .3s, transform .2s ease-in; color: #0d1117; background: #f6f8fa; }
  .active .cn-tile { animation: cn-tile .6s cubic-bezier(.3,1.5,.4,1) both calc(var(--i) * 45ms + 300ms); }
  .cn-tile.g { background: #f6f8fa; } .cn-tile.g.grey { background: #d0d7de; }
  .cn-tile b { font: 700 38px/1 var(--mono); }
  .cn-tile svg { width: 38px; height: 38px; fill: #0d1117; }
  .cn-tile.flip { transform: rotateY(90deg); }
  .cn-tile.flop { transform: rotateY(0); transition: transform .26s cubic-bezier(.3,1.6,.4,1); }
  .cn-vs { display: flex; justify-content: center; align-items: flex-start; gap: 70px; }
  .cn-vs > b { font: 500 40px/86px var(--mono); color: #8b949e; }
  .cn-lane { width: 400px; display: flex; flex-direction: column; align-items: center; gap: 18px; }
  .cn-pill { position: relative; overflow: hidden; width: 100%; height: 86px; border: 2px solid var(--c); border-radius: 43px; color: var(--c);
    font: 500 38px/82px var(--mono); letter-spacing: .06em; text-transform: uppercase; }
  .cn-pill i { position: absolute; inset: 0; width: 0; background: var(--c); opacity: .22; }
  .cn-pill span { position: relative; }
  .cn-tray { display: flex; flex-wrap: wrap; gap: 8px; justify-content: center; min-height: 52px; width: 100%; }
  .cn-tray svg { width: 30px; height: 30px; fill: var(--c); animation: cn-pop .35s cubic-bezier(.3,1.6,.4,1) both; }
  .cn-slow { --c: #4493f8; } .cn-fast { --c: #3fb950; }
  .cn-mascot { position: absolute; left: 0; bottom: 0; width: 440px; height: 900px; overflow: hidden; pointer-events: none; }
  .cn-mascot svg { position: absolute; left: -240px; bottom: -80px; width: 480px; height: 660px; overflow: visible; }
  body.light .cn-stop { color: #1f2328; } body.light .cn-go { color: #116329; }
  body.light .cn-split .cn-vis { box-shadow: 0 30px 90px #1f232826, 0 0 0 1px #1f23281f; }
  body.light .cn-vs > b { color: #424a53; }
  body.light .cn-slow { --c: #0550ae; } body.light .cn-fast { --c: #116329; }
  body.light .cn-pill i { opacity: .14; }
  /* horizontal motion only: no vertical band push or fade for the slide itself; split copy enters left and the visual right,
     centred copy alternates sides (the visual's first child left, last right, a <b> separator pops); all leave the way they came */
  .slide.cn:is(.up-in, .down-in, .leaving) { animation: none; }
  .slide.cn.fadeout { opacity: 1; }
  .slide.cn-split.active .cn-copy > * { animation: cn-l .9s cubic-bezier(.2,.9,.25,1) both; }
  .slide.cn-split.active .cn-copy > :nth-child(2) { animation-delay: .12s; }
  .slide.cn-split.active .cn-copy > :nth-child(3) { animation-delay: .24s; }
  .slide.cn-split.active .cn-copy > :nth-child(n+4) { animation-delay: .36s; }
  .slide.cn-split.active .cn-vis { animation: cn-r .9s cubic-bezier(.2,.9,.25,1) both .1s; }
  .slide.cn-split:is(.fadeout, .leaving) .cn-copy > * { animation: cn-lo .55s cubic-bezier(.6,0,.85,.3) both !important; }
  .slide.cn-split:is(.fadeout, .leaving) .cn-vis { animation: cn-ro .55s cubic-bezier(.6,0,.85,.3) both !important; }
  .cn-center.active .cn-copy > :nth-child(odd):not(.cn-vs), .cn-center.active .cn-vs > :first-child { animation: cn-l .9s cubic-bezier(.2,.9,.25,1) both; }
  .cn-center.active .cn-copy > :nth-child(even):not(.cn-vs), .cn-center.active .cn-vs > :last-child { animation: cn-r .9s cubic-bezier(.2,.9,.25,1) both; }
  .cn-center.active .cn-copy > :nth-child(2) { animation-delay: .15s !important; }
  .cn-center.active .cn-copy > .cn-vis:not(.cn-vs), .cn-center.active .cn-vs > * { animation-delay: .45s !important; }
  .cn-center.active .cn-vs > b { animation: cn-vs .5s cubic-bezier(.3,1.6,.4,1) both 1.05s !important; }
  .cn-center.active .cn-copy > :nth-child(4) { animation-delay: .8s !important; }
  .cn-center.active .cn-copy > :nth-child(5) { animation-delay: .95s !important; }
  .cn-center.active .cn-copy > :nth-child(n+6) { animation-delay: 1.1s !important; }
  .cn-center:is(.fadeout, .leaving) .cn-copy > :nth-child(odd):not(.cn-vs), .cn-center:is(.fadeout, .leaving) .cn-vs > :first-child {
    animation: cn-lo .55s cubic-bezier(.6,0,.85,.3) both !important; }
  .cn-center:is(.fadeout, .leaving) .cn-copy > :nth-child(even):not(.cn-vs), .cn-center:is(.fadeout, .leaving) .cn-vs > :last-child {
    animation: cn-ro .55s cubic-bezier(.6,0,.85,.3) both !important; }
  .cn-center:is(.fadeout, .leaving) .cn-vs > b { animation: cn-vso .25s ease-in both !important; }
  .cn.active .cn-mascot svg { animation: cn-l 1s cubic-bezier(.2,.9,.25,1) both .3s, cn-bob 3.2s ease-in-out infinite 1.3s; }
  .cn:is(.fadeout, .leaving) .cn-mascot svg { animation: cn-lo .55s cubic-bezier(.6,0,.85,.3) both !important; }
  @keyframes cn-l { from { opacity: 0; transform: translateX(-1500px); } }
  @keyframes cn-r { from { opacity: 0; transform: translateX(1500px); } }
  @keyframes cn-lo { to { opacity: 0; transform: translateX(-1500px); } }
  @keyframes cn-ro { to { opacity: 0; transform: translateX(1500px); } }
  @keyframes cn-vs { from { opacity: 0; transform: scale(0); } }
  @keyframes cn-vso { to { opacity: 0; transform: scale(0); } }
  @keyframes cn-pop { from { transform: scale(0); } }
  @keyframes cn-bob { 50% { transform: translateY(-14px); } }
  @keyframes cn-tile { from { transform: scale(0) rotate(-20deg); } }
  /* GitHub skin slide templates also keep their layout under other skins. */
  .gh-mona { color: var(--gh-ink, light-dark(#1f2328, #f0f6fc)); background: var(--gh-canvas, light-dark(#f1f5f2, #0d1117)); }
  .gh-mona-art { position: absolute; inset: 0; width: 100%; height: 100%; pointer-events: none; }
  .gh-mona-band { fill: light-dark(#e9edec, #161b22); }
  .gh-mona-rules { fill: none; stroke: var(--gh-rule, light-dark(#d9d9d9, #3d444d)); stroke-width: 2; }
  .gh-mona-kicker { position: absolute; left: 96px; right: 96px; top: 24px; margin: 0;
    font: 400 24px/1.2 var(--mono); letter-spacing: .14em; text-transform: uppercase; }
  .slide .gh-mona-title { position: absolute; left: 88px; right: 88px; top: 96px; margin: 0;
    color: inherit; font: 800 152px/1.08 var(--display); font-variation-settings: "wght" 800, "wdth" 110;
    letter-spacing: -.02em; text-transform: uppercase; text-wrap: balance; overflow-wrap: anywhere; }
  .gh-floating-mona.cn-center .cn-copy { left: 360px; right: 100px; }
  .gh-floating-mona.cn-split .cn-copy { left: 360px; width: 620px; }
  .gh-floating-mona .cn-mascot { width: 360px; }
  @media (prefers-reduced-motion: reduce) { .gh-floating-mona .cn-mascot svg { animation: none !important; } }
  /* Dracula skin templates (frame, codeTour, device) also keep their look under other skins. */
  .dr-frame { position: relative; box-sizing: border-box; display: flex; flex-direction: column; width: 100%; height: 100%; min-width: 0; min-height: 0;
    color: #f8f8f2; color-scheme: dark; }
  .dr-frame-editor, .dr-frame-terminal, .dr-frame-browser { overflow: hidden; border: 1px solid #44475a; border-radius: 18px; background: #282a36;
    box-shadow: 0 0 0 1px #bd93f926, 0 28px 80px -18px #191a21b3, 0 0 90px -30px #bd93f980; }
  .dr-frame-bar { flex: none; display: flex; align-items: center; gap: 18px; height: 56px; padding: 0 22px; box-sizing: border-box;
    border-bottom: 1px solid #44475a; background: #21222c; color: #a4acd4; font: 500 21px/1 var(--mono); }
  .dr-frame-dots { display: flex; flex: none; gap: 10px; }
  .dr-frame-dots i { width: 15px; height: 15px; border-radius: 50%; background: #ff5555; }
  .dr-frame-dots i:nth-child(2) { background: #f1fa8c; }
  .dr-frame-dots i:nth-child(3) { background: #50fa7b; }
  .dr-frame-title, .dr-frame-url { min-width: 0; overflow: hidden; white-space: nowrap; text-overflow: ellipsis; }
  .dr-frame-editor .dr-frame-title { align-self: stretch; display: flex; align-items: center; padding: 0 22px; margin-bottom: -1px;
    border-top: 3px solid #ff79c6; background: #282a36; color: #f8f8f2; }
  .dr-frame-url { flex: 1; max-width: 900px; margin: 0 auto; padding: 9px 22px; border-radius: 999px; background: #282a36; color: #bcc2e0; text-align: center; }
  .dr-frame-screen { position: relative; display: flex; flex-direction: column; flex: 1; min-height: 0; overflow: hidden; background: #282a36; }
  .dr-frame-screen > img { display: block; width: 100%; height: 100%; object-fit: cover; object-position: top center; }
  .dr-frame-screen > .cr-ansi { flex: 1; min-height: 0; overflow: auto; border: 0; border-radius: 0; }
  .dr-frame-terminal .dr-frame-screen { background: #191a21; }
  .dr-frame-phone { width: auto; aspect-ratio: 9 / 19.5; padding: 16px; border-radius: 64px; background: #191a21;
    box-shadow: inset 0 0 0 3px #44475a, 0 0 0 2px #6272a4, 0 28px 80px -18px #191a21b3, 0 0 90px -30px #ff79c680; }
  .dr-frame-phone::before { content: ""; position: absolute; z-index: 1; top: 30px; left: 50%; width: 26%; height: 30px; border-radius: 999px;
    background: #000; transform: translateX(-50%); }
  .dr-frame-phone .dr-frame-screen { border-radius: 48px; }
  .dr-frame-laptop { width: auto; aspect-ratio: 16 / 10.6; margin-bottom: 30px; padding: 20px 20px 26px; border-radius: 26px 26px 6px 6px;
    background: #191a21; box-shadow: inset 0 0 0 3px #44475a, 0 0 90px -30px #bd93f980; }
  .dr-frame-laptop::after { content: ""; position: absolute; left: -7%; right: -7%; bottom: -30px; height: 30px; border-radius: 4px 4px 22px 22px;
    background: linear-gradient(#6272a4, #44475a 45%, #21222c); }
  .dr-frame-laptop .dr-frame-screen { border-radius: 6px; }
  .dr-tour, .dr-device { display: flex; flex-direction: column; gap: 32px; padding: 64px 96px 60px; box-sizing: border-box; }
  .dr-tour > .cr-head, .dr-device > .cr-head { flex: none; }
  :where(.dr-tour, .dr-device) > .cr-head > h2 { font: 700 68px/1.08 var(--display); letter-spacing: -.02em; }
  :where(.dr-tour, .dr-device) > .cr-head > .kicker { font: 600 22px/1 var(--mono); letter-spacing: .14em; text-transform: uppercase;
    color: var(--dracula-pink, light-dark(#a3144d, #ff79c6)); }
  .dr-tour-body { flex: 1; min-height: 0; display: grid; grid-template-columns: minmax(0, 1fr) 500px; grid-template-rows: minmax(0, 1fr); align-items: center; gap: 48px; }
  .dr-tour-body > .dr-frame { height: auto; max-height: 100%; }
  .dr-tour .dr-tour-code { position: relative; padding: 20px 0; font: 500 25px/1.55 var(--mono); }
  .dr-tour .cr-ansi-l { transition: opacity .3s, background-color .3s, border-color .3s; }
  .dr-tour .dr-focus .cr-ansi-l:not(.dr-on) { opacity: .45; }
  .dr-tour .cr-ansi-l.dr-on { background: #44475a; border-left-color: #ff79c6; }
  .dr-tour-side { display: flex; flex-direction: column; justify-content: center; gap: 22px; min-width: 0; }
  .dr-tour-pips { display: flex; gap: 8px; }
  .dr-tour-pips i { flex: 1; height: 6px; border-radius: 3px; background: var(--dracula-line, light-dark(#dcdce8, #44475a)); transition: background .3s; }
  .dr-tour-pips i.on { background: linear-gradient(90deg, var(--dracula-purple, light-dark(#644ac9, #bd93f9)), var(--dracula-pink, light-dark(#a3144d, #ff79c6))); }
  .dr-tour-meta { display: flex; justify-content: space-between; gap: 16px; font: 600 22px/1.2 var(--mono); letter-spacing: .08em; }
  .dr-tour-count { color: var(--dracula-pink, light-dark(#a3144d, #ff79c6)); }
  .dr-tour-where { color: var(--dracula-ink-3, light-dark(#55557a, #a4acd4)); }
  .dr-tour-note { margin: 0; font: 400 36px/1.38 var(--sans); text-wrap: pretty; }
  .dr-device-fig { flex: 1; min-height: 0; margin: 0; display: flex; flex-direction: column; align-items: center; gap: 22px; }
  .dr-device-fig > .dr-frame { flex: 1; min-height: 0; }
  .dr-device-editor .dr-device-fig > .dr-frame, .dr-device-terminal .dr-device-fig > .dr-frame, .dr-device-browser .dr-device-fig > .dr-frame { width: min(100%, 1500px); }
  .dr-device-fig > figcaption { flex: none; max-width: 1400px; text-align: center; font: 400 28px/1.35 var(--sans);
    color: var(--dracula-ink-3, light-dark(#55557a, #a4acd4)); }
  @media (prefers-reduced-motion: reduce) { .dr-tour .cr-ansi-l, .dr-tour-pips i { transition: none; } }
  @media (forced-colors: active) { .dr-frame { border: 2px solid CanvasText; } .dr-tour .cr-ansi-l.dr-on { outline: 3px solid Highlight; } }
  /* aw.history: scrolling timeline (track translates, cards fade in as the playhead crosses them) */
  .hs { position: relative; overflow: hidden; font-family: var(--sans); color: #f0f6fc; --c: #4493f8;
    mask-image: linear-gradient(90deg, transparent, #000 5%, #000 95%, transparent); }
  .hs-date { position: absolute; left: 0; right: 0; top: 0; text-align: center; font: 800 132px/1 var(--sans); letter-spacing: -.02em;
    color: transparent; -webkit-text-stroke: 2px rgba(121,192,255,.22); pointer-events: none; white-space: nowrap; }
  .hs-date.flip { animation: hs-flip .45s cubic-bezier(.2,.9,.25,1) both; }
  .hs-track { position: absolute; left: 0; top: 0; bottom: 0; will-change: transform; }
  .hs-axis, .hs-fill { position: absolute; top: calc(var(--axis) - 2px); height: 4px; border-radius: 2px; }
  .hs-axis { background: rgba(240,246,252,.14); }
  .hs-fill { background: linear-gradient(90deg, rgba(68,147,248,.2), var(--c)); width: 0; }
  .hs-head { position: absolute; top: calc(var(--axis) - 11px); width: 22px; height: 22px; margin-left: -11px; border-radius: 50%;
    background: #f0f6fc; box-shadow: 0 0 0 6px rgba(68,147,248,.35); }
  .hs-tick { position: absolute; top: calc(var(--axis) + 10px); width: 1px; height: 12px; background: rgba(240,246,252,.3); }
  .hs-tick span { position: absolute; top: 16px; left: 0; transform: translateX(-50%); font: 500 17px/1 var(--mono); color: #8b949e; white-space: nowrap; }
  .hs-tick.yr { height: 20px; background: rgba(240,246,252,.6); }
  .hs-tick.yr span { font-weight: 700; color: #f0f6fc; font-size: 20px; }
  .hs-ev { position: absolute; top: var(--axis); width: 0; height: 0; }
  .hs-dot { position: absolute; left: -9px; top: -9px; width: 18px; height: 18px; border-radius: 50%; background: #0d1117; border: 3px solid rgba(240,246,252,.3);
    transition: border-color .3s, background .3s, transform .3s; }
  .hs-stem { position: absolute; left: -1px; width: 2px; background: linear-gradient(var(--c), transparent); opacity: 0; transition: opacity .35s; }
  .hs-stem.up { bottom: 9px; background: linear-gradient(transparent, var(--c)); }
  .hs-stem.down { top: 9px; }
  .hs-card { position: absolute; left: -24px; display: flex; gap: 14px; align-items: center; width: max-content; max-width: 380px; padding: 14px 18px;
    border-radius: 14px; background: rgba(22,27,34,.92); border: 1px solid rgba(240,246,252,.12); border-left: 4px solid var(--c);
    opacity: 0; transition: opacity .4s, transform .5s cubic-bezier(.2,.9,.25,1); }
  .hs-card.up { transform: translateY(24px); }
  .hs-card.down { transform: translateY(-24px); }
  .hs-txt { display: flex; flex-direction: column; gap: 4px; min-width: 0; }
  .hs-txt time { font: 600 17px/1 var(--mono); color: #8b949e; }
  .hs-txt b { font: 700 28px/1.15 var(--sans); color: #f0f6fc; }
  .hs-txt span { font: 400 19px/1.3 var(--sans); color: #c9d1d9; }
  .hs-txt .hs-who { font: 500 15px/1 var(--mono); color: #8b949e; }
  .hs-face { flex: none; width: 56px; height: 56px; border-radius: 50%; object-fit: cover; background: #0d1117; display: grid; place-items: center; }
  .hs-face.eng svg { width: 60%; height: 60%; }
  .hs-card.big { max-width: 460px; padding: 18px 22px; background: rgba(22,27,34,.97); border-color: var(--c); }
  .hs-card.big b { font-size: 38px; }
  .hs-ev.on .hs-card { opacity: 1; transform: none; }
  .hs-ev.on .hs-stem { opacity: 1; }
  .hs-ev.on .hs-dot { border-color: var(--c); background: var(--c); }
  .hs-ev.on:has(.big) .hs-dot { transform: scale(1.5); }
  @keyframes hs-flip { from { opacity: 0; transform: translateY(-40px) rotateX(70deg); } }
  /* aw.activity: Insights-style contribution grid (cells fill as show() advances) */
  .ac { display: inline-flex; flex-direction: column; gap: 12px; padding: 18px 20px 16px; border-radius: 12px; border: 1px solid rgba(240,246,252,.12);
    background: rgba(13,17,23,.78); font-family: var(--sans); color: #f0f6fc; opacity: .45; transition: opacity .6s; }
  .ac.on { opacity: 1; }
  .ac-g { display: block; overflow: visible; }
  .ac-c { transition: opacity .25s; }
  .ac-c.off { fill: rgba(240,246,252,.07); }
  .ac-c.hot { filter: drop-shadow(0 0 4px #39d353); }
  .ac-cap { display: flex; justify-content: space-between; align-items: baseline; gap: 24px; font: 500 15px/1 var(--mono); letter-spacing: .12em;
    text-transform: uppercase; color: #8b949e; }
  .ac-n { font: 600 15px/1 var(--mono); letter-spacing: .08em; color: #8b949e; }
  .ac-n b { font: 700 34px/1 var(--sans); letter-spacing: 0; color: #f0f6fc; font-variant-numeric: tabular-nums; margin-right: 4px; }
  /* aw.crew: grouped bubbles (positions set by tick); boxes and bubbles pop in on the active slide */
  .cw { position: relative; font-family: var(--sans); color: #f0f6fc; touch-action: none; }
  .cw-box { position: absolute; border-radius: 22px; border: 1px solid color-mix(in srgb, var(--c) 45%, #3d444d);
    background: linear-gradient(180deg, color-mix(in srgb, var(--c) 14%, #161b228c), color-mix(in srgb, var(--c) 3%, #161b228c) 60%);
    box-shadow: inset 0 1px 0 color-mix(in srgb, var(--c) 30%, transparent); }
  .cw-box > b { position: absolute; left: 22px; right: 56px; top: 14px; overflow: hidden; white-space: nowrap; text-overflow: ellipsis; font: 700 26px/1 var(--sans); color: var(--c); }
  .cw-box > span, .cw-tag > span { position: absolute; right: 16px; top: 11px; min-width: 30px; padding: 4px 9px; box-sizing: border-box; text-align: center;
    border-radius: 2em; font: 600 18px/1 var(--mono); color: #f0f6fc; background: color-mix(in srgb, var(--c) 30%, #3d444d); }
  .cw-host { position: absolute; left: 18px; top: 52px; max-width: calc(100% - 36px); box-sizing: border-box; display: flex; align-items: center; gap: 10px; padding: 4px 14px 4px 4px; border-radius: 2em;
    background: color-mix(in srgb, var(--c) 14%, #0d111799); border: 1px solid color-mix(in srgb, var(--c) 45%, transparent); white-space: nowrap; }
  .cw-hf { width: 40px; height: 40px; border-radius: 50%; object-fit: cover; box-shadow: 0 0 0 2px var(--c); display: grid; place-items: center; }
  .cw-hf.eng svg { width: 56%; height: 56%; }
  .cw-host > div { min-width: 0; }
  .cw-hf { flex: none; }
  .cw-host b { display: block; overflow: hidden; text-overflow: ellipsis; font: 700 18px/1.1 var(--sans); color: #f0f6fc; }
  .cw-host span { display: block; font: 500 13px/1.2 var(--sans); letter-spacing: .12em; text-transform: uppercase; color: #9198a1; }
  .cw-tag { position: absolute; left: 0; width: 210px; transform: translateY(-50%); }
  .cw-tag > b { display: block; padding-right: 56px; font: 600 20px/1.2 var(--mono); letter-spacing: .2em; text-transform: uppercase; color: var(--c); }
  .cw-tag > span { top: 0; right: 0; }
  .cw-tag .cw-host { position: relative; left: 0; top: 12px; display: inline-flex; }
  .cw-key { position: absolute; right: 0; bottom: calc(100% + 18px); display: flex; gap: 26px; }
  .cw-key span { display: flex; align-items: center; gap: 10px; font: 600 20px/1 var(--mono); color: #f0f6fcd0; }
  .cw-key i { width: 16px; height: 16px; border-radius: 50%; background: var(--c); box-shadow: 0 0 16px var(--c); }
  .cw-b { position: absolute; left: 0; top: 0; will-change: transform; }
  .cw-ring { position: absolute; inset: -6px; border-radius: 50%; background: var(--ring); box-shadow: 0 0 26px -6px var(--c); animation: cw-spin var(--spin, 6s) linear infinite; }
  .cw-face { position: absolute; inset: 0; width: 100%; height: 100%; border-radius: 50%; object-fit: cover; background: #0d1117; border: 4px solid #0d1117;
    box-sizing: border-box; display: grid; place-items: center; transition: scale .3s cubic-bezier(.3,1.6,.4,1); }
  .cw-b:hover .cw-face { scale: 1.04; }
  .cw-face.eng svg { width: 56%; height: 56%; }
  .cw-l { position: absolute; left: 50%; top: calc(100% + 12px); transform: translateX(-50%); text-align: center; white-space: nowrap; pointer-events: none; }
  .cw-l b { display: block; font: 600 19px/1.1 var(--sans); color: #f0f6fc; }
  .cw-l b.long { font-size: 16px; }
  .cw-l span { display: block; font: 400 15px/1.2 var(--mono); color: #8b949e; }
  .active .cw-box, .active .cw-tag { animation: cw-in .9s cubic-bezier(.2,.9,.2,1) both calc(var(--i) * 110ms + 150ms); }
  .active .cw-b { animation: cw-pop .8s cubic-bezier(.2,1.1,.3,1) both calc(var(--i) * 70ms + 300ms); }
  .active .cw-key span { animation: rise .7s cubic-bezier(.2,.9,.2,1) both calc(var(--i) * 80ms + 500ms); }
  @keyframes cw-in { from { opacity: 0; translate: 0 30px; scale: .98; } }
  @keyframes cw-pop { from { opacity: 0; scale: .6; } }
  @keyframes cw-spin { to { rotate: 360deg; } }
  /* aw.crew community wall: labelled blocks of round avatars; .cw-lap when they overlap to keep the minimum size */
  .cw-comm { touch-action: auto; }
  .cw-ch { position: absolute; display: flex; align-items: center; gap: 14px; height: 40px; border-bottom: 1px solid color-mix(in srgb, var(--c) 40%, #3d444d); }
  .cw-ch > b { font: 600 20px/1 var(--mono); letter-spacing: .2em; text-transform: uppercase; color: var(--c); }
  .cw-ch > span { padding: 4px 10px; border-radius: 2em; font: 600 18px/1 var(--mono); color: #f0f6fc; background: color-mix(in srgb, var(--c) 30%, #3d444d); }
  .cw-a { --ring: light-dark(#fff, #0d1117); position: absolute; width: var(--sz); height: var(--sz); border-radius: 50%;
    background: color-mix(in srgb, var(--c) 22%, light-dark(#fff, #161b22)); box-shadow: 0 0 0 2px var(--ring); transition: scale .2s, box-shadow .2s; }
  .cw-a:hover { z-index: 1; scale: 1.5; box-shadow: 0 0 0 2px var(--ring), 0 0 0 4px var(--c); }
  .cw-af { display: grid; place-items: center; width: 100%; height: 100%; border-radius: 50%; object-fit: cover; }
  .cw-af.eng svg { width: 56%; height: 56%; }
  .active .cw-ch { animation: cw-in .7s cubic-bezier(.2,.9,.2,1) both calc(var(--i) * 140ms + 150ms); }
  @media (prefers-reduced-motion: reduce) { .cw-ring, .active .cw-box, .active .cw-tag, .active .cw-b, .active .cw-key span, .active .cw-ch { animation: none; } .cw-face, .cw-a { transition: none; } }
  `);

  // ---------- opt-in HTML card connectors ----------
  /** @type {WeakMap<HTMLElement, { position: string, changed: boolean, count: number }>} */
  const connectHosts = new WeakMap();
  /** @type {CracktroDeck.Services["connect"]} */
  function htmlConnect(container, pairs, options = {}) {
    const shape = options.shape ?? "straight";
    const edges = pairs.map(([from, to]) => {
      if (!(from instanceof HTMLElement) || !(to instanceof HTMLElement) || from === container || to === container || !container.contains(from) || !container.contains(to))
        throw new Error("CracktroDeck.connect: endpoints must be HTML descendants of container");
      return { from, to, path: document.createElementNS("http://www.w3.org/2000/svg", "path") };
    });
    if (shape !== "straight" && shape !== "curve") throw new Error("CracktroDeck.connect: shape must be straight or curve");
    const checkStep = n => {
      if (!Number.isInteger(n) || n < 0) throw new Error("CracktroDeck.connect: step must be a nonnegative integer");
      return n;
    };
    let step = checkStep(options.step ?? edges.length), running = false, destroyed = false, frame = 0;
    let host = connectHosts.get(container);
    if (!host) {
      host = { position: container.style.position, changed: false, count: 0 };
      connectHosts.set(container, host);
    }
    host.count++;
    const el = document.createElementNS("http://www.w3.org/2000/svg", "svg");
    el.setAttribute("class", "cr-connect");
    el.setAttribute("aria-hidden", "true");
    el.setAttribute("focusable", "false");
    Object.assign(el.style, { position: "absolute", left: "0", top: "0", width: "100%", height: "100%", overflow: "visible", pointerEvents: "none" });
    const style = document.createElementNS("http://www.w3.org/2000/svg", "style");
    style.textContent = "@keyframes cr-connect-flow { to { stroke-dashoffset: -28; } }";
    el.append(style);
    for (const { path } of edges) {
      path.setAttribute("class", "cr-connect-line");
      path.setAttribute("fill", "none");
      path.setAttribute("stroke", "currentColor");
      path.setAttribute("stroke-width", "2");
      path.setAttribute("stroke-dasharray", "8 6");
      el.append(path);
    }
    container.append(el);
    const motion = () => {
      for (const { path } of edges) path.style.animation = running && !reducedMotion() ? "cr-connect-flow 1s linear infinite" : "none";
    };
    function redraw() {
      if (destroyed) return;
      // Builders run before attachment, when computed positioning is not yet available.
      if (container.isConnected && !host.changed && getComputedStyle(container).position === "static") {
        host.changed = true;
        container.style.position = "relative";
      }
      const box = el.getBoundingClientRect(), w = el.clientWidth, h = el.clientHeight;
      el.setAttribute("viewBox", `0 0 ${w || 1} ${h || 1}`);
      const sx = box.width / w, sy = box.height / h;
      edges.forEach(({ from, to, path }, i) => {
        const a = from.getBoundingClientRect(), b = to.getBoundingClientRect();
        const visible = i < step && from.isConnected && to.isConnected && container.contains(from) && container.contains(to) && a.width > 0 && a.height > 0 && b.width > 0 && b.height > 0 && sx > 0 && sy > 0 && Number.isFinite(sx) && Number.isFinite(sy);
        path.style.visibility = visible ? "visible" : "hidden";
        if (!visible) { path.removeAttribute("d"); return; }
        const ax = (a.left + a.width / 2 - box.left) / sx, ay = (a.top + a.height / 2 - box.top) / sy;
        const bx = (b.left + b.width / 2 - box.left) / sx, by = (b.top + b.height / 2 - box.top) / sy;
        const horizontal = Math.abs(bx - ax) >= Math.abs(by - ay);
        const sign = Math.sign(horizontal ? bx - ax : by - ay) || 1;
        const x1 = ax + (horizontal ? sign * a.width / sx / 2 : 0), y1 = ay + (horizontal ? 0 : sign * a.height / sy / 2);
        const x2 = bx - (horizontal ? sign * b.width / sx / 2 : 0), y2 = by - (horizontal ? 0 : sign * b.height / sy / 2);
        const bend = Math.abs(horizontal ? x2 - x1 : y2 - y1) / 2 * sign;
        path.setAttribute("d", shape === "straight" ? `M ${x1} ${y1} L ${x2} ${y2}` :
          `M ${x1} ${y1} C ${x1 + (horizontal ? bend : 0)} ${y1 + (horizontal ? 0 : bend)} ${x2 - (horizontal ? bend : 0)} ${y2 - (horizontal ? 0 : bend)} ${x2} ${y2}`);
      });
    }
    const schedule = () => {
      if (!frame && running) frame = requestAnimationFrame(() => { frame = 0; redraw(); });
    };
    const observer = new ResizeObserver(schedule);
    const stop = () => {
      running = false;
      observer.disconnect();
      window.removeEventListener("resize", schedule);
      container.removeEventListener("scroll", schedule, true);
      motionSubs.delete(motion);
      cancelAnimationFrame(frame);
      frame = 0;
      motion();
    };
    const start = () => {
      if (destroyed || running) return;
      running = true;
      new Set([container, ...edges.flatMap(({ from, to }) => [from, to])]).forEach(node => observer.observe(node));
      window.addEventListener("resize", schedule);
      container.addEventListener("scroll", schedule, true);
      motionSubs.add(motion);
      motion();
      redraw();
    };
    start();
    return {
      el, redraw, start, stop,
      step(n) { step = checkStep(n); redraw(); },
      destroy() {
        if (destroyed) return;
        stop();
        destroyed = true;
        el.remove();
        if (!--host.count) {
          if (host.changed && container.style.position === "relative") container.style.position = host.position;
          connectHosts.delete(container);
        }
      },
    };
  }
  // ---------- slide workers ----------
  /** @type {CracktroDeck.API["registerWorker"]} */
  function registerWorker(slide, name) {
    if (!slide?.el || typeof name !== "string" || !/^[a-zA-Z0-9_-]+$/.test(name))
      throw new TypeError("CracktroDeck.registerWorker: expected a slide and a worker file stem");
    const { enter, leave } = slide;
    let active = false, nextId = 0;
    /** @type {Worker | undefined} */
    let worker;
    const pending = new Map();
    const stop = error => {
      worker?.terminate();
      worker = undefined;
      removeEventListener("pagehide", unload);
      for (const call of pending.values()) call.reject(error);
      pending.clear();
    };
    const unload = () => stop(new DOMException(`Slide worker ${name} unloaded`, "AbortError"));
    slide.enter = function (dir) {
      active = true;
      return enter?.call(this, dir);
    };
    slide.leave = function (dir) {
      active = false;
      unload();
      return leave?.call(this, dir);
    };
    const call = (...args) => new Promise((resolve, reject) => {
      if (!active) throw new DOMException(`Slide worker ${name} is inactive`, "InvalidStateError");
      if (!worker) {
        const current = new Worker(new URL("slide-worker.js", RUNTIME_SRC), { name });
        worker = current;
        addEventListener("pagehide", unload);
        current.onerror = event => {
          if (worker === current) stop(new Error(event.message || `Failed to load slide worker ${name}`));
        };
        current.onmessageerror = () => {
          if (worker === current) stop(new Error(`Cannot deserialize reply from slide worker ${name}`));
        };
        current.onmessage = ({ data }) => {
          if (worker !== current) return;
          const call = pending.get(data?.id);
          if (!call) return;
          pending.delete(data.id);
          if (data.error) call.reject(Object.assign(new Error(data.error.message), { name: data.error.name }));
          else call.resolve(data.result);
        };
      }
      const id = ++nextId;
      // postMessage clones now (and can throw); replies arrive on a later turn.
      worker.postMessage({ id, args });
      pending.set(id, { resolve, reject });
    });
    return Object.assign(call, { pending: () => pending.size });
  }

  // Only these built-in scripts can be loaded. UAS reads each preceding global at registration time.
  /** @type {Record<CracktroDeck.LazyEngineId, [string, string][]>} */
  const engineScripts = {
    graph: [["graph.js", "CracktroGraph"]],
    kinetic: [["kinetic.js", "CracktroKinetic"]],
    repotown: [["repotown.js", "CracktroRepotown"]],
    uas: [["sim.js", "CracktroSim"], ["uas.js", "CracktroUAS"], ["uas-explorer.js", "CracktroUASExplorer"], ["uas-modules.js", "CracktroUASModules"]],
  };
  /** @type {Map<string, Promise<void>>} */
  const engineLoads = new Map();
  /** @type {CracktroDeck.API["lazyEngine"]} */
  function lazyEngine(id, options) {
    if (typeof id !== "string" || !Object.hasOwn(engineScripts, id)) throw new Error("CracktroDeck.lazyEngine: unknown engine");
    const { el, wait, prewarm } = options;
    const base = new URL(".", RUNTIME_SRC || location.href).href;
    const load = async () => {
      for (const [file, name] of engineScripts[id]) {
        const ready = () => Reflect.get(window, name);
        if (ready()) continue;
        let pending = engineLoads.get(file);
        if (!pending) {
          pending = new Promise((resolve, reject) => {
            const script = document.createElement("script");
            script.src = new URL(file, base).href;
            script.onload = () => ready() ? resolve(undefined) : reject(new Error(`${file} did not register ${name}`));
            script.onerror = () => reject(new Error(`could not load ${file}`));
            document.head.appendChild(script);
          }).finally(() => engineLoads.delete(file));
          engineLoads.set(file, pending);
        }
        await pending;
      }
    };
    /** @type {ReturnType<CracktroDeck.LazyEngineOptions["mount"]> | undefined} */
    let inner;
    let visit = 0;
    const mount = () => {
      inner ??= options.mount(base);
      if (prewarm) window.removeEventListener("cracktro:slide", approach);
      wait.hidden = true;
      return inner;
    };
    async function approach(/** @type {Event} */ event) {
      const index = Array.from(el.parentElement?.children || []).indexOf(el);
      if (inner || index < 0 || Math.abs(index - /** @type {CustomEvent} */ (event).detail.index) !== 1) return;
      try {
        await load();
        if (prewarm === "mount" && !inner) await mount().prefetch?.();
        else window.removeEventListener("cracktro:slide", approach);
      } catch (error) {
        // Speculative failures must not interrupt the current slide. Entry retries and reports failures in place.
        debugLog("cracktro:lazy")(id, error);
      }
    }
    if (prewarm) window.addEventListener("cracktro:slide", approach);
    return {
      async enter(direction = 1) {
        const current = ++visit;
        try {
          if (!inner) await load();
          if (current === visit) await mount().enter?.(direction);
        } catch (error) {
          if (current !== visit) return;
          wait.hidden = false;
          wait.textContent = options.error(error instanceof Error ? error.message : String(error));
        }
      },
      leave(direction) {
        ++visit;
        inner?.leave?.(direction);
      },
      steps: () => inner?.steps?.() ?? [0, options.steps],
      onNext: () => inner?.onNext?.() ?? false,
      onPrev: () => inner?.onPrev?.() ?? false,
      describe: (step, total, direction) => inner?.describe?.(step, total, direction),
      remaining: () => inner?.remaining?.() ?? 0,
      still: () => inner?.still?.(),
    };
  }

  // ---------- slide modules ----------
  // A deck may keep each slide in its own file (deck/<id>.js) that calls CracktroDeck.slide({ id, css, build });
  // index.html loads those files before deck.js, and create() without `slides` builds them in load order.
  /** @type {CracktroDeck.SlideModule[]} */
  const MODULES = [];
  /** @param {CracktroDeck.SlideModule} mod */
  function slide(mod) {
    if (!mod || typeof mod.id !== "string" || !mod.id) throw new Error("CracktroDeck.slide: id is required");
    if (typeof mod.build !== "function") throw new Error(`CracktroDeck.slide: #${mod.id} needs build(services)`);
    if (MODULES.some(m => m.id === mod.id)) throw new Error(`CracktroDeck.slide: #${mod.id} is registered twice`);
    MODULES.push(mod);
    if (DIAGNOSE) {
      const src = /** @type {HTMLScriptElement | null} */ (document.currentScript)?.src;
      if (src) diagModules.set(mod.id, src);
    }
  }
  /** @param {CracktroDeck.SlideModule[]} modules @param {CracktroDeck.Services & Record<string, any>} kit @returns {CracktroDeck.Slide[]} */
  const buildModules = (modules, kit) =>
    modules.map(m => {
      const safeId = m.id.replace(/[^a-zA-Z0-9_-]/g, "-");
      const uid = (name = "id") => `cr-${safeId}-${name}`;
      const url = (name = "id") => `url(#${uid(name)})`;
      const s = m.build({ uid, url, ...kit });
      if (!s || typeof s !== "object" || !s.el) throw new Error(`CracktroDeck.slide: #${m.id} build() must return a slide with an el`);
      if (s.id == null) s.id = m.id;
      else if (s.id !== m.id) throw new Error(`CracktroDeck.slide: #${m.id} build() returned #${s.id}`);
      if (m.scope) s.el?.setAttribute?.("data-slide-scope", m.id);
      return s;
    });

  // ---------- content loader ----------
  // CracktroDeck.load({ content, as, parse, ...config }) reads the deck's content (a URL, a list of URLs, or an async
  // function), hands it to the deck's own parse callback and calls create() with the result. The engine never reads
  // the content: parse owns the format. It returns slides (an array or a factory), a config fragment merged over the
  // rest of config, or nothing; a fragment's `order` lists the registered slide module ids to build, in that order.
  // Failures reject the promise and dispatch the window event cracktro:error ({ detail: { error } }).
  const LOAD_AS = ["text", "json", "arrayBuffer", "blob"];
  /** @param {string} url @param {string} as */
  const readContent = async (url, as) => {
    if (typeof url !== "string" || !url) throw new TypeError("CracktroDeck.load: content must be a URL, a list of URLs or a function returning the content");
    let res;
    try {
      res = await fetch(url);
    } catch (e) {
      const hint = location.protocol === "file:" ? " (a page opened from file:// cannot fetch; serve the deck over HTTP)" : "";
      throw new Error(`CracktroDeck.load: could not fetch ${url}${hint}: ${/** @type {Error} */ (e)?.message || e}`, { cause: e });
    }
    if (!res.ok) throw new Error(`CracktroDeck.load: ${url} returned HTTP ${res.status}`);
    return res[as]();
  };
  /** @param {string[]} order */
  const orderModules = order => {
    if (!Array.isArray(order) || !order.every(id => typeof id === "string")) throw new TypeError("CracktroDeck.load: order must be a list of slide module ids");
    const byId = new Map(MODULES.map(m => [m.id, m]));
    const missing = order.filter(id => !byId.has(id));
    if (missing.length) throw new Error(`CracktroDeck.load: order names unregistered slide module(s) ${missing.map(id => `#${id}`).join(", ")}`);
    if (new Set(order).size !== order.length) throw new Error("CracktroDeck.load: order lists a slide module twice");
    const left = MODULES.filter(m => !order.includes(m.id)).map(m => `#${m.id}`);
    if (left.length) console.warn(`CracktroDeck.load: order leaves out registered slide module(s) ${left.join(", ")}`);
    MODULES.splice(0, MODULES.length, ...order.map(id => /** @type {CracktroDeck.SlideModule} */ (byId.get(id))));
  };
  /** @param {CracktroDeck.LoadConfig} config @returns {Promise<CracktroDeck.Controller>} */
  async function load(config) {
    try {
      const { content, as = "text", parse, ...rest } = config || /** @type {any} */ ({});
      if (typeof parse !== "function") throw new TypeError("CracktroDeck.load: parse(content, context) is required");
      if (!LOAD_AS.includes(as)) throw new TypeError(`CracktroDeck.load: as must be one of ${LOAD_AS.join(", ")}, not ${JSON.stringify(as)}`);
      const data =
        typeof content === "function" ? await content() : Array.isArray(content) ? await Promise.all(content.map(url => readContent(url, as))) : await readContent(content, as);
      const out = await parse(data, { modules: MODULES.map(m => m.id) });
      if (out != null && typeof out !== "object" && typeof out !== "function") throw new TypeError("CracktroDeck.load: parse must return slides, a config object or nothing");
      const { order, ...fragment } = Array.isArray(out) || typeof out === "function" ? { slides: out } : out || {};
      if (order !== undefined) orderModules(order);
      return create({ ...rest, ...fragment });
    } catch (error) {
      window.dispatchEvent(new CustomEvent("cracktro:error", { detail: { error } }));
      throw error;
    }
  }

  // ---------- derived light colours ----------
  // In light mode a band authored dark is shown light (autoLight), and its deck colours follow automatically: each colour
  // literal in the deck's CSS (colour properties and custom properties) and in its slides' inline styles and SVG colour
  // attributes is mirrored (mirrorRgb keeps its hue and its contrast with the canvas). CSS rules are restated under
  // :where(body.cr-auto-light) :is(<selector>), which keeps each selector's specificity, so rules the author already
  // wrote for light bands (selectors naming .light) still win; those rules, light-dark() values and prefers-color-scheme
  // blocks are left alone. Inline colours become light-dark(mirrored, dark): the stage's color-scheme follows the band.
  // Canvas drawing, images and styles slide code sets later are not adjusted; they use light-dark() or check
  // document.body.classList.contains("light").
  const COLOR_PROP = /^(?:color|caret-color|accent-color|fill|stroke|stop-color|flood-color|lighting-color|outline-color|column-rule-color|text-decoration-color|text-emphasis-color|-webkit-text-fill-color|-webkit-text-stroke-color|background-color|background-image|border-image-source|border(?:-(?:top|right|bottom|left|block-start|block-end|inline-start|inline-end))?-color|box-shadow|text-shadow|filter|--.+)$/;
  const COLOR_TOKEN = /--[\w-]+|#[0-9a-f]{3,8}\b|\b(?:rgba?|hsla?|hwb|lab|lch|oklab|oklch|color)\([^()]*\)|\b[a-z]+\b/gi;
  const NOT_COLOR = new Set([
    "currentcolor", "transparent", "inherit", "initial", "unset", "revert", "none",
    // Keep the viewer's system palette intact, especially in forced-colors mode.
    "accentcolor", "accentcolortext", "activetext", "buttonborder", "buttonface", "buttontext", "canvas", "canvastext",
    "field", "fieldtext", "graytext", "highlight", "highlighttext", "linktext", "mark", "marktext", "selecteditem", "selecteditemtext", "visitedtext",
  ]);
  /** @type {CanvasRenderingContext2D | null | undefined} */
  let colorCtx;
  const mirrored = new Map();
  /** @param {string} token @returns {string | null} */
  const transformColor = (token, transform, cache) => {
    if (cache.has(token)) return cache.get(token);
    let out = null;
    if (!NOT_COLOR.has(token.toLowerCase()) && CSS.supports("color", token) && (colorCtx ??= document.createElement("canvas").getContext("2d"))) {
      // the canvas normalises any sRGB colour to #rrggbb or rgba(r, g, b, a)
      colorCtx.fillStyle = "#000";
      colorCtx.fillStyle = token;
      const v = String(colorCtx.fillStyle);
      const m = /^#[0-9a-f]{6}$/i.exec(v) || /^rgba\((\d+), (\d+), (\d+), ([\d.]+)\)$/.exec(v);
      if (m) {
        const x = transform(m.length === 1 ? hexRgb(v) : m.slice(1, 4).map(Number));
        out = m.length === 1 || +m[4] === 1 ? rgbHex(x) : `rgb(${x.join(" ")} / ${m[4]})`;
      }
    }
    cache.set(token, out);
    return out;
  };
  const mirrorColor = token => transformColor(token, mirrorRgb, mirrored);
  const colorValue = (value, color) => (/light-dark\(|url\(|["']/i.test(value) ? value : value.replace(COLOR_TOKEN, t => color(t) ?? t));
  /** @param {string} value */
  const mirrorValue = value => colorValue(value, mirrorColor);
  /** @param {CSSStyleDeclaration} style */
  const colorProperties = style => {
    const names = Array.from(style).filter(name => COLOR_PROP.test(name) && style.getPropertyValue(name));
    // With a var(), CSSOM can expose the background only as a shorthand until substitution.
    if (!style.backgroundColor && style.background) names.push("background");
    return names;
  };
  // Split a selector list at top-level commas.
  /** @param {string} text */
  const selectorList = text => {
    const out = [];
    let depth = 0, start = 0;
    for (let i = 0; i < text.length; i++) {
      const c = text[i];
      if (c === "(" || c === "[") depth++;
      else if (c === ")" || c === "]") depth--;
      else if (c === "," && !depth) {
        out.push(text.slice(start, i).trim());
        start = i + 1;
      }
    }
    out.push(text.slice(start).trim());
    return out.filter(Boolean);
  };
  const PSEUDO_ELEMENT = /::?(?:before|after|first-line|first-letter|marker|placeholder|selection|backdrop|file-selector-button|-webkit-[\w-]+)(?:\([^)]*\))?$/i;
  /** @param {string} text */
  const stripCssComments = text => {
    let out = "", q = "";
    for (let i = 0; i < text.length; i++) {
      const c = text[i];
      if (q) {
        out += c;
        if (c === "\\") { if (i + 1 < text.length) out += text[++i]; }
        else if (c === q) q = "";
      } else if (c === '"' || c === "'") {
        q = c;
        out += c;
      } else if (c === "/" && text[i + 1] === "*") {
        const end = text.indexOf("*/", i + 2);
        if (end < 0) break;
        i = end + 1;
      } else out += c;
    }
    return out;
  };
  /** @param {string} sel @param {string} scopeAttr */
  const scopeSlideSelector = (sel, scopeAttr) => {
    const pe = PSEUDO_ELEMENT.exec(sel)?.[0] || "";
    const raw = sel.slice(0, sel.length - pe.length).trim();
    if (!raw || raw === ":scope") return `${scopeAttr}${pe}`;
    if (/^(?::root|html|body)(?![\w-])[^\s>+~]*$/i.test(raw)) return `${raw} :where(${scopeAttr})${pe}`;
    const s = raw.replace(/:scope(?![\w-])/g, `:where(${scopeAttr})`);
    return `:is(${s}):where(${scopeAttr}, ${scopeAttr} *)${pe}`;
  };
  /** @param {string} css @param {string} id */
  const scopeSlideCss = (css, id) => {
    if (!css || !css.trim()) return "";
    const safeId = id.replace(/[^a-zA-Z0-9_-]/g, "-");
    const scopeAttr = `[data-slide-scope="${id.replace(/\\/g, "\\\\").replace(/"/g, '\\"')}"]`;
    const clean = stripCssComments(css);
    /** @type {Map<string, string>} */
    const kfMap = new Map();
    for (const m of clean.matchAll(/@(?:-webkit-)?keyframes\s+([a-zA-Z_][\w-]*)/gi)) {
      const name = m[1];
      if (!name.startsWith(`cr-${safeId}-`)) kfMap.set(name, `cr-${safeId}-${name}`);
    }
    const rewriteDecls = (/** @type {string} */ body) =>
      kfMap.size
        ? body.replace(/(animation(?:-name)?\s*:\s*)([^;}]+)/gi, (_, prop, val) =>
            prop + val.replace(/\b([a-zA-Z_][\w-]*)\b/g, (/** @type {string} */ tok) => kfMap.get(tok) || tok))
        : body;
    const walk = (/** @type {string} */ src) => {
      let out = "", q = "", paren = 0, start = 0;
      for (let i = 0; i < src.length; i++) {
        const c = src[i];
        if (q) {
          if (c === "\\") i++;
          else if (c === q) q = "";
          continue;
        }
        if (c === '"' || c === "'") { q = c; continue; }
        if (c === "(") { paren++; continue; }
        if (c === ")" && paren > 0) { paren--; continue; }
        if (paren > 0) continue;
        if (c === ";") {
          const stmt = src.slice(start, i + 1).trim();
          if (stmt) out += `${stmt}\n`;
          start = i + 1;
        } else if (c === "{") {
          const prelude = src.slice(start, i).trim();
          let depth = 1, j = i + 1, bq = "";
          for (; j < src.length && depth > 0; j++) {
            const bc = src[j];
            if (bq) {
              if (bc === "\\") j++;
              else if (bc === bq) bq = "";
            } else if (bc === '"' || bc === "'") bq = bc;
            else if (bc === "{") depth++;
            else if (bc === "}") depth--;
          }
          const body = src.slice(i + 1, j - 1);
          if (/^@(?:-webkit-)?keyframes\b/i.test(prelude)) {
            const head = prelude.replace(/^(@(?:-webkit-)?keyframes\s+)([a-zA-Z_][\w-]*)/i, (_, at, name) => `${at}${kfMap.get(name) || name}`);
            out += `${head} {${body}}\n`;
          } else if (/^@(?:font-face|property|page)\b/i.test(prelude)) {
            out += `${prelude} {${body}}\n`;
          } else if (prelude.startsWith("@")) {
            out += `${prelude} {\n${walk(body)}}\n`;
          } else {
            const sels = selectorList(prelude).map(sel => scopeSlideSelector(sel, scopeAttr));
            if (sels.length) out += `${sels.join(", ")} {${rewriteDecls(body)}}\n`;
          }
          start = j;
          i = j - 1;
        }
      }
      return out;
    };
    return walk(clean);
  };
  /** @param {CracktroDeck.SlideModule} m */
  const moduleCss = m => (!m.css ? "" : m.scope ? scopeSlideCss(m.css, m.id) : m.css);
  // The selector scoped to derived light bands, with the same specificity.
  /** @param {string} sel */
  const lightSelector = (sel, scope = "cr-auto-light") => {
    const pe = PSEUDO_ELEMENT.exec(sel)?.[0] || "";
    const s = sel.slice(0, sel.length - pe.length);
    if (/^(?::root|html)(?![\w-])[^\s>+~]*$/i.test(s)) return `${s}:where(:has(> body.${scope}))${pe}`;
    if (/^body(?![\w-])[^\s>+~]*$/i.test(s)) return `${s}:where(.${scope})${pe}`;
    return `:where(body.${scope}) :is(${s || "*"})${pe}`;
  };
  /** @param {CSSRuleList} rules @returns {string} */
  const lightRules = (rules, value = mirrorValue, scope = "cr-auto-light") => {
    let css = "";
    for (const rule of rules) {
      if (rule instanceof CSSStyleRule) {
        const decls = [];
        for (const name of colorProperties(rule.style)) {
          const v = rule.style.getPropertyValue(name), m = value(v);
          if (m !== v) decls.push(`${name}: ${m}${rule.style.getPropertyPriority(name) ? " !important" : ""}`);
        }
        const sels = decls.length ? selectorList(rule.selectorText).filter(sel => !/\.light(?![\w-])/.test(sel)) : [];
        if (sels.length) css += `${sels.map(sel => lightSelector(sel, scope)).join(", ")} { ${decls.join("; ")} }\n`;
      } else if ("cssRules" in rule && !(rule instanceof CSSKeyframesRule) && !/prefers-color-scheme/i.test(rule.cssText.slice(0, rule.cssText.indexOf("{")))) {
        const inner = lightRules(/** @type {CSSGroupingRule} */ (rule).cssRules, value, scope);
        if (inner) css += `${rule.cssText.slice(0, rule.cssText.indexOf("{"))}{\n${inner}}\n`;
      }
    }
    return css;
  };
  const SVG_COLORS = ["fill", "stroke", "stop-color", "flood-color", "lighting-color"];
  // Light versions of the deck's colours for the slides that may be shown derived light: CSS rules for the deck's style
  // sheets and SVG colour attributes (zero specificity, like the attributes), with the slides' inline styles rewritten.
  /** @param {(CSSStyleSheet | null)[]} sheets @param {Element[]} roots */
  const deriveLight = (sheets, roots) => {
    let css = sheets.map(sheet => (sheet ? lightRules(sheet.cssRules) : "")).join("");
    const attrs = new Set();
    for (const root of roots)
      for (const el of [root, ...root.querySelectorAll("*")]) {
        const style = /** @type {HTMLElement} */ (el).style;
        for (const name of style ? colorProperties(style) : []) {
          const v = style.getPropertyValue(name);
          const m = mirrorValue(v) === v ? v : v.replace(COLOR_TOKEN, t => (mirrorColor(t) ? `light-dark(${mirrorColor(t)}, ${t})` : t));
          if (m !== v) style.setProperty(name, m, style.getPropertyPriority(name));
        }
        for (const name of SVG_COLORS) {
          const v = el.getAttribute(name);
          if (v == null || !mirrorColor(v.trim())) continue;
          el.setAttribute("data-cr-light", "");
          attrs.add(`:where(body.cr-auto-light [data-cr-light][${name}="${CSS.escape(v)}"]) { ${name}: ${mirrorColor(v.trim())} }`);
        }
      }
    return css + [...attrs].join("\n");
  };

  // ---------- create ----------
  // config: { slides (array, or factory receiving services; omit to build CracktroDeck.slide modules), kit, themes, bands, solo, prototypes, tours, last, sound, css, width, height }.
  // Returns a controller: { slides, rows, go, next, prev, band, current }.
  /** @type {AbortController | undefined} */
  let webMcpRegistration;
  /** @param {CracktroDeck.Config} config */
  /** @type {CracktroDeck.Controller | null} the deck the last create() built, for scripts and tests */
  let DECK = null;
  const validIcon = icon => (typeof icon === "string" && Object.hasOwn(AW_ICONS, icon)) ||
    (Array.isArray(icon) && icon.length && icon.every(d => typeof d === "string"));
  const deckIcon = icon => typeof icon === "string" ? awIconSvg(icon) : svgElement("svg", { viewBox: "0 0 24 24" }, icon.map(d => path(d)));

  // Deck scripts may register before create/load or add tools to the running deck.
  const toolbar = chromeElement("div", { class: "cr-toolbar", role: "group", "aria-label": "Deck tools" });
  for (const t of ["touchstart", "touchend"]) toolbar.addEventListener(t, e => e.stopPropagation(), { passive: true });
  /** @type {Map<string, HTMLButtonElement>} */
  const toolbarButtons = new Map();
  /** @type {(() => void) | undefined} */
  let layoutToolbar;
  /** @type {CracktroDeck.API["registerToolbarButton"]} */
  function registerToolbarButton(options) {
    const { id, label, icon, visibility = "show", onClick } = options || {};
    const where = "CracktroDeck.registerToolbarButton";
    if (typeof id !== "string" || !id.trim()) throw new TypeError(`${where}: id is required`);
    if (toolbarButtons.has(id)) throw new Error(`${where}: ${id} is registered twice`);
    if (typeof label !== "string" || !label.trim()) throw new TypeError(`${where}: label is required`);
    if (!validIcon(icon)) throw new TypeError(`${where}: icon must be a CracktroDeck.aw.icons name or a list of 24-grid SVG paths`);
    if (!["show", "kiosk", "both"].includes(visibility)) throw new TypeError(`${where}: visibility must be "show", "kiosk" or "both"`);
    if (typeof onClick !== "function") throw new TypeError(`${where}: onClick is required`);
    const mark = deckIcon(icon);
    mark.setAttribute("aria-hidden", "true");
    const button = deckElement("button", {
      class: "cr-dock-action", type: "button", title: label, "aria-label": label,
      "data-toolbar-id": id, "data-visibility": visibility,
      onclick: e => {
        e.stopPropagation();
        if (DECK && button.getClientRects().length)
          onClick({ deck: DECK, button, mode: document.body.classList.contains("kiosk") ? "kiosk" : "show" });
      },
    }, mark);
    toolbarButtons.set(id, button);
    toolbar.append(button);
    layoutToolbar?.();
    return () => {
      if (toolbarButtons.get(id) !== button) return;
      toolbarButtons.delete(id);
      button.remove();
      layoutToolbar?.();
    };
  }

  // Band header templates: `bands[group]` is a [title, subtitle, id?] tuple or an object { title, subtitle?, id?, kicker?,
  // question?, icon?, chapters? } the runtime renders as the band's title slide. Both normalise to the object form; bad entries throw.
  const BAND_KEYS = ["title", "subtitle", "id", "kicker", "question", "icon", "chapters"];
  const bandSpecs = bands => {
    const out = {};
    for (const [group, b] of Object.entries(bands || {})) {
      const where = `CracktroDeck.create: bands.${group}`;
      const spec = Array.isArray(b) ? { title: b[0], subtitle: b[1], id: b[2] } : b;
      if (!spec || typeof spec !== "object") throw new TypeError(`${where} must be a [title, subtitle, id?] tuple or a { title, ... } object`);
      const extra = Object.keys(spec).filter(k => !BAND_KEYS.includes(k));
      if (extra.length) throw new TypeError(`${where} has unknown key(s) ${extra.join(", ")}; known: ${BAND_KEYS.join(", ")}`);
      if (typeof spec.title !== "string" || !spec.title.trim()) throw new TypeError(`${where}.title must be a nonempty string`);
      for (const k of ["subtitle", "id", "kicker", "question"])
        if (spec[k] !== undefined && typeof spec[k] !== "string") throw new TypeError(`${where}.${k} must be a string`);
      const icon = spec.icon;
      if (icon !== undefined && !validIcon(icon))
        throw new TypeError(`${where}.icon must be a CracktroDeck.aw.icons name (${Object.keys(AW_ICONS).join(", ")}) or a list of 24-grid SVG path strings`);
      const chapters = spec.chapters;
      if (chapters !== undefined && (!Array.isArray(chapters) || chapters.length < 2 ||
        !chapters.every(c => Array.isArray(c) && c.length === 2 && c.every(t => typeof t === "string" && t.trim()))))
        throw new TypeError(`${where}.chapters must contain at least two [start slide id, label] pairs`);
      out[group] = { title: spec.title.trim(), subtitle: (spec.subtitle || "").trim(), id: spec.id, kicker: spec.kicker?.trim() || "", question: spec.question?.trim() || "", icon, chapters };
    }
    return out;
  };
  /** @param {string | null} token */
  function createLiveSlide(token) {
    /** @type {{ controller: AbortController, binding: CracktroDeck.LiveSlideData } | undefined} */
    let active;
    function stop() {
      if (!active) return;
      const { controller, binding } = active;
      active = undefined;
      controller.abort();
      try {
        binding.reset();
      } catch (error) {
        console.warn("Cracktro: could not reset live slide data", error);
      }
    }
    /** @param {CracktroDeck.LiveSlideData} binding */
    async function start(binding) {
      stop();
      if (!token) return;
      const controller = new AbortController();
      const { signal } = controller;
      active = { controller, binding };
      try {
        if (!/^[a-z0-9]+(?:-[a-z0-9]+)*$/.test(binding.query)) throw new Error("Invalid live query ID");
        const response = await fetch(`/.cracktro/live/${binding.query}`, {
          headers: { Authorization: `Bearer ${token}` }, signal, redirect: "error",
        });
        if (response.status === 404) return;
        if (!response.ok) throw new Error(`HTTP ${response.status}`);
        const { data, asOf } = await response.json();
        if (signal.aborted) return;
        if (!data || typeof data !== "object" || typeof asOf !== "string" || !Number.isFinite(Date.parse(asOf))) {
          throw new Error("Invalid live data response");
        }
        binding.render(data, asOf);
      } catch (error) {
        if (!signal.aborted) {
          console.warn("Cracktro: could not refresh live slide data", error);
          stop();
        }
      }
    }
    return { start, stop };
  }
  function create(config = {}) {
    const h = chromeElement;
    const savedPlacement = document.querySelector('meta[name="cracktro-slide-placement"]')?.getAttribute("content");
    /** @type {{ bands?: string[], slides?: [string, {group: string, parent: string | null}][], chapters?: [string, number[]][] }} */
    const placement = savedPlacement ? JSON.parse(decodeURIComponent(savedPlacement)) : {};
    const placements = new Map(placement.slides);
    const chapterPositions = new Map(placement.chapters);
    const { width: W = 1920, height: H = 1080, css = "", bands: BANDS_IN = {}, solo: SOLO = {}, prototypes: PROTO = {}, tours: TOURS = {}, last = null, scheme: SCHEME = "auto" } = config;
    const BANDS = bandSpecs(BANDS_IN);
    if (SCHEME !== "auto" && !Object.hasOwn(SCHEMES, SCHEME)) throw new Error(`CracktroDeck.create: scheme must be "dark", "light" or "auto", not ${JSON.stringify(SCHEME)}`);
    for (const [name, sk] of Object.entries(config.skins || {}))
      if (sk?.scheme !== undefined && !Object.hasOwn(SCHEMES, sk.scheme)) throw new Error(`CracktroDeck.create: skin ${JSON.stringify(name)} scheme must be "dark" or "light", not ${JSON.stringify(sk.scheme)}`);
    const { animationLoops: LOOPS = DEFAULT_LOOPS } = config;
    if (LOOPS !== Infinity && !(Number.isInteger(LOOPS) && LOOPS > 0))
      throw new Error(`CracktroDeck.create: animationLoops must be a positive integer or Infinity, not ${typeof LOOPS === "number" ? LOOPS : JSON.stringify(LOOPS)}`);
    MAX_LOOPS = LOOPS;
    // Bands start from the authored scheme's theme ("auto" decks are authored dark).
    const SCHEME_THEME = SCHEMES[SCHEME === "light" ? "light" : "dark"];
    const prefersLight = matchMedia("(prefers-color-scheme: light)");
    // scheme "auto": the viewer's pick from the slide map's Light mode switch (aw-scheme) beats prefers-color-scheme
    // until the system preference changes again; no pick follows the system.
    /** @type {"dark" | "light" | null} */
    let schemePick = null;
    if (SCHEME === "auto")
      try {
        const v = localStorage.getItem(SCHEME_KEY);
        if (v === "dark" || v === "light") schemePick = v;
      } catch {}
    const prefLightNow = () => (schemePick ? schemePick === "light" : prefersLight.matches);
    const visionKey = storeKey("aw-color-vision");
    /** @type {CracktroDeck.ColorVision} */
    let colorVision = "off";
    try {
      const saved = localStorage.getItem(visionKey);
      if (Object.hasOwn(VISION, saved)) colorVision = /** @type {CracktroDeck.ColorVision} */ (saved);
    } catch {}
    const viewport = desktopViewport(config, location.search);
    if (viewport && Object.values(viewport).every(n => Number.isFinite(n) && n >= 320 && n <= 16384)) {
      DESKTOP_VIEWPORT = viewport;
      document.body.classList.add("cr-force-desktop");
      let meta = document.querySelector('meta[name="viewport"]');
      if (!meta) document.head.append(meta = deckElement("meta", { name: "viewport" }));
      meta.setAttribute("content", `width=${viewport.width}, viewport-fit=cover`);
    }
    // the presenter window stays silent: the audience window plays the sound
    const sfx = (!EMBED && !PRESENTER && config.sound) || SILENT;
    activeSound = sfx;
    const services = { h: deckElement, s: svgElement, letters, resetIndex, reveal, stepper, registerWorker, kbd, keys, head, card, font, connect: htmlConnect, sound: sfx, current: () => slides[cur] };
    // A tour's `engine` fixes aw.pickEngine for the deck opened on it (#id&tour=name, or ?tour=name without a hash),
    // set before the kit and slides build since they draw their engines once.
    /** @param {string | undefined} name @returns {CracktroDeck.Engine | ""} */
    const tourEngineOf = name => {
      const e = name != null && Object.hasOwn(TOURS, name) ? TOURS[name]?.engine : undefined;
      return typeof e === "string" && AW_ENGINES.includes(/** @type {CracktroDeck.Engine} */ (e)) ? /** @type {CracktroDeck.Engine} */ (e) : "";
    };
    awTourEngine = tourEngineOf(
      (() => {
        const m = /[#&]tour=([^&]*)/.exec(location.hash);
        try {
          if (m) return decodeURIComponent(m[1]);
        } catch {}
        return location.hash.length > 1 ? undefined : new URLSearchParams(location.search).getAll("tour").at(-1);
      })()
    );
    if (config.slides && MODULES.length) throw new Error("CracktroDeck.create: pass config.slides or register slides with CracktroDeck.slide, not both");
    // config.kit adds the deck's shared helpers and data to the services each slide builder receives.
    const kit = config.kit ? { ...services, ...config.kit(services) } : services;
    const modules = config.slides ? [] : [...MODULES];
    const authored = typeof config.slides === "function" ? config.slides(kit) : config.slides ? [...config.slides] : buildModules(modules, kit);
    const lockStorageKey = (kind, name) => `cracktro-${kind}:${location.pathname}:${name}`;
    const requiredTours = new Set();
    const requiredSlides = new Set();
    const visitedTours = new Map();
    const failedProgress = new Set();
    const savedProgress = new Set();
    function hasProgress(kind, name) {
      const key = lockStorageKey(kind, name);
      if (savedProgress.has(key)) return true;
      try {
        if (localStorage.getItem(key) === "1") {
          savedProgress.add(key);
          return true;
        }
      } catch { /* Viewing remains available when browser storage is disabled. */ }
      return false;
    }
    function recordProgress(kind, name) {
      const key = lockStorageKey(kind, name);
      if (failedProgress.has(key) || hasProgress(kind, name)) return false;
      try {
        localStorage.setItem(key, "1");
        savedProgress.add(key);
        return true;
      } catch (error) {
        failedProgress.add(key);
        console.warn(`CracktroDeck: cannot save ${kind} progress for "${name}"`, error);
        return false;
      }
    }
    /** @typedef {{tour?: string, day?: string, time: number, afterSlides: readonly string[]}} SlideLockRule */
    /** @type {Map<CracktroDeck.Slide, SlideLockRule>} */
    const locks = new Map();
    /** @type {Map<string, SlideLockRule>} */
    const lockRules = new Map();
    const tourCompleted = name => hasProgress("tour", name);
    const eligible = rule => Date.now() >= rule.time && (!rule.tour || tourCompleted(rule.tour)) &&
      rule.afterSlides.every(id => hasProgress("slide", id));
    function lockDetails(rule) {
      return [
        rule.day ? h("p", {}, "Available from ", h("time", { datetime: rule.day }, rule.day), " (UTC).") : null,
        rule.tour ? h("p", {}, `Visit every stop in the “${TOURS[rule.tour].title || rule.tour}” tour to unlock.`) : null,
        rule.afterSlides.length ? h("p", { class: "cr-lock-progress" }) : null,
        rule.tour && !EMBED && !PRESENTER ? h("button", {
          class: "cr-lock-action", type: "button", onclick: () => tour(rule.tour),
        }, "Start tour") : null,
        h("p", { class: "cr-lock-status", role: "status" }),
      ];
    }
    const slides = authored.map(original => {
      const position = placements.get(original.id);
      const slide = position ? Object.assign(original, { group: position.group, under: undefined }) : original;
      if (slide.lock === undefined) return slide;
      const { id, group, key, under } = slide;
      const { tour, notBefore: day, afterSlides } = slide.lock ?? {};
      if (!id) throw new Error("CracktroDeck: a locked slide needs a stable id");
      const where = `CracktroDeck: slide #${id} lock`;
      if (tour === undefined && day === undefined && afterSlides === undefined)
        throw new Error(`${where} requires tour, notBefore or afterSlides`);
      if (tour !== undefined && (typeof tour !== "string" || !tour || !Object.hasOwn(TOURS, tour)))
        throw new Error(`${where} names an unknown tour: ${JSON.stringify(tour)}`);
      const time = typeof day === "string" ? Date.parse(`${day}T00:00:00Z`) : -Infinity;
      if (day !== undefined && (typeof day !== "string" || !/^\d{4}-\d{2}-\d{2}$/.test(day) ||
        !Number.isFinite(time) || new Date(time).toISOString().slice(0, 10) !== day))
        throw new Error(`${where}.notBefore must be a valid YYYY-MM-DD date`);
      if (afterSlides !== undefined && (!Array.isArray(afterSlides) || !afterSlides.length ||
        afterSlides.some(dep => typeof dep !== "string" || !dep)))
        throw new Error(`${where}.afterSlides must be a nonempty list of slide ids`);
      if (tour) requiredTours.add(tour);
      const rule = { tour, day, time, afterSlides: [...new Set(afterSlides || [])] };
      rule.afterSlides.forEach(dep => requiredSlides.add(dep));
      lockRules.set(id, rule);
      if (eligible(rule)) return slide;
      const placeholder = { id, group, key, under, el: h("section", { class: "slide cr-locked-slide" },
        h("div", { class: "cr-lock-card" },
          strokeIcon({ "aria-hidden": "true" }, path("M7 11V7a5 5 0 0 1 10 0v4M5 11h14v10H5zM12 15v2")),
          h("h2", {}, "Slide locked"), ...lockDetails(rule))) };
      locks.set(placeholder, rule);
      return placeholder;
    });
    if (!slides.length) throw new Error("CracktroDeck.create: no slides");
    // Skins (data only): config.skins maps a name to an overlay of band themes, chrome tokens, typography and
    // sound style; config.skin names the default (else the first). A link's `skin` param, then the viewer's
    // last pick (localStorage), choose the starting one. T cycles them.
    const SKINS = config.skins || {};
    const SKIN_NAMES = Object.keys(SKINS);
    const skinOk = n => typeof n === "string" && Object.hasOwn(SKINS, n);
    const SKIN_DEFAULT = skinOk(config.skin) ? config.skin : SKIN_NAMES[0] || "";
    let skin = (() => {
      const p = skinParam();
      if (skinOk(p)) return p;
      try {
        const v = localStorage.getItem(SKIN_KEY);
        if (skinOk(v)) return v;
      } catch {}
      return SKIN_DEFAULT;
    })();
    const THEME = {};
    const GROUPS = [...new Set(slides.map(s => s.group))];
    // Forced-light decks and skins stay light; a dark skin takes precedence over auto mode.
    /** @returns {"dark" | "light"} */
    const modeFor = (sk, prefLight = prefLightNow()) => {
      if (SCHEME === "light" || sk?.scheme === "light") return "light";
      if (sk?.scheme === "dark") return "dark";
      return colorVision === "off" && SCHEME === "auto" && prefLight ? "light" : "dark";
    };
    // scheme default (DEFAULT_THEME, or LIGHT_THEME for scheme "light") < config.themes[g] < skin.band < skin.dark or
    // skin.light (by the band's own light flag) < skin.bands[g], except the keys a band theme lists in `fixed` (e.g.
    // Brand Grid's pure white, gridless background), which no skin changes. In light mode a band authored dark is
    // `derived`: autoLight(that dark theme) < config.lightThemes[g] < skin.light, its fixed keys again winning.
    const resolveTheme = (g, sk = SKINS[skin], mode = modeFor(sk)) => {
      const base = { ...SCHEME_THEME, ...config.themes?.[g] };
      const kept = Object.fromEntries((base.fixed || []).map(k => [k, base[k]]));
      const own = { ...base, ...sk?.band, ...(base.light ? sk?.light : sk?.dark), ...sk?.bands?.[g], ...kept, light: !!base.light };
      if (mode === "dark" || own.light) return mode === "dark" && !own.light && colorVision !== "off" ? visionTheme(own, colorVision) : own;
      const lit = { ...autoLight(own), ...config.lightThemes?.[g] };
      const keptLit = Object.fromEntries((base.fixed || []).map(k => [k, lit[k]]));
      return { ...lit, ...sk?.light, ...keptLit, light: true, derived: true };
    };
    /** @type {"dark" | "light"} */
    let MODE = "dark";
    const buildThemes = () => {
      MODE = modeFor(SKINS[skin]);
      document.documentElement.dataset.scheme = MODE;
      document.documentElement.dataset.colorVision = colorVision;
      GROUPS.forEach(g => (THEME[g] = resolveTheme(g)));
    };
    buildThemes();
    // A row's display name: its band title, its solo label, or the raw group id.
    const rowName = g => BANDS[g]?.title || SOLO[g] || g;
    const runtimeStyle = Object.assign(document.createElement("style"), { textContent: runtimeCss(W, H) });
    document.head.append(runtimeStyle);
    const allCss = [css, ...modules.map(moduleCss)].filter(Boolean).join("\n");
    const deckCssEl = allCss ? Object.assign(document.createElement("style"), { textContent: allCss }) : null;
    if (deckCssEl) document.head.append(deckCssEl);
    // Keep source colours as var() fallbacks before deriveLight rewrites them. Scoped variables switch palettes
    // reversibly without !important overriding colours that slide code subsequently animates.
    const visionInline = slides.flatMap(s => [s.el, ...s.el.querySelectorAll("*")]).flatMap((el, i) => {
      const style = /** @type {HTMLElement} */ (el).style;
      const declarations = colorProperties(style).flatMap(name => {
        const value = style.getPropertyValue(name);
        const hasColor = colorValue(value, token => !NOT_COLOR.has(token.toLowerCase()) && CSS.supports("color", token) ? "cr-color" : null) !== value;
        if (!hasColor) return [];
        const variable = `--cr-vision-${i}-${name}`;
        style.setProperty(name, `var(${variable}, ${value})`, style.getPropertyPriority(name));
        return [{ name: variable, value }];
      });
      for (const name of SVG_COLORS) {
        const value = el.getAttribute(name);
        if (value) declarations.push({ name, value });
      }
      if (declarations.length) el.setAttribute("data-cr-vision", String(i));
      return declarations.length ? [{ i, declarations }] : [];
    });
    const visionCssEl = Object.assign(document.createElement("style"), { id: "cracktro-color-vision" });
    document.head.append(visionCssEl);
    const visionColors = new Map();
    const visionCss = new Map();
    const visionValue = value => {
      if (colorVision === "off") return value;
      if (!visionColors.has(colorVision)) visionColors.set(colorVision, new Map());
      return colorValue(value, token => transformColor(token, rgb => visionRgb(rgb, colorVision), visionColors.get(colorVision)));
    };
    const paintVision = th => {
      const active = colorVision !== "off" && MODE === "dark" && !th.light;
      document.body.classList.toggle("cr-color-vision", active);
      if (!active) return;
      if (!visionCss.has(colorVision)) {
        const scope = "cr-color-vision:not(.cracktro-reading)";
        const rules = [runtimeStyle.sheet, deckCssEl?.sheet].filter(Boolean).map(sheet => lightRules(sheet.cssRules, visionValue, scope));
        for (const { i, declarations } of visionInline) {
          for (const { name, value } of declarations) {
            const adjusted = visionValue(value);
            const attr = SVG_COLORS.includes(name) ? `[${name}="${CSS.escape(value)}"]` : "";
            if (value !== adjusted) rules.push(`:where(body.${scope} [data-cr-vision="${i}"]${attr}) { ${name}: ${adjusted} }`);
          }
        }
        visionCss.set(colorVision, rules.join("\n"));
      }
      const css = visionCss.get(colorVision);
      if (visionCssEl.textContent !== css) visionCssEl.textContent = css;
    };
    // Derived light bands' colours (deriveLight), built the first time one shows, right after the deck CSS so they win.
    /** @type {HTMLStyleElement | null} */
    let lightCssEl = null;
    const paintLight = th => {
      if (th.derived && !lightCssEl) {
        const lit = new Set(GROUPS.filter(g => !{ ...SCHEME_THEME, ...config.themes?.[g] }.light));
        lightCssEl = Object.assign(document.createElement("style"), { id: "cracktro-auto-light" });
        // band headers are the runtime's, already painted from THEME
        lightCssEl.textContent = deriveLight([deckCssEl?.sheet || null], slides.filter(s => lit.has(s.group) && !s.header).map(s => s.el));
        if (deckCssEl) deckCssEl.after(lightCssEl);
        else document.head.append(lightCssEl);
      }
      document.body.classList.toggle("light", !!th.light);
      document.body.classList.toggle("cr-auto-light", !!th.derived);
      paintVision(th);
    };
    // Typography: config.type overlaid by the skin's type, rendered after the deck CSS so it wins. The @font-face rules
    // sit in their own element, rewritten only when they change: rewriting them reloads every face, and text would be
    // measured (band-header tiles fitted) with fallback metrics until the reload ends.
    const typeEl = Object.assign(document.createElement("style"), { id: "cracktro-type" });
    const typeVarsEl = document.createElement("style");
    // The active skin's own CSS (skin.css), last so it wins over the deck CSS and derived light rules.
    const skinCssEl = Object.assign(document.createElement("style"), { id: "cracktro-skin" });
    document.head.append(typeEl, typeVarsEl, skinCssEl);
    let tokenKeys = [];
    // Tokens are authored for the deck's scheme (a light-mode skin's own for light); in light mode a dark deck's are
    // mirrored like its CSS, then config.lightTokens and the skin's lightTokens configure them explicitly.
    const tokensFor = (sk, mode) => {
      const defaults = { "--surface": mode === "light" ? "#ffffff" : "#151b23" };
      if (mode !== "light") return Object.fromEntries(Object.entries({ ...defaults, ...config.tokens, ...sk.tokens }).map(([k, v]) => [k, visionValue(String(v))]));
      const lightOf = t => (SCHEME === "light" ? t : Object.fromEntries(Object.entries(t || {}).map(([k, v]) => [k, mirrorValue(String(v))])));
      return { ...defaults, ...lightOf(config.tokens), ...(sk.scheme === "light" ? sk.tokens : lightOf(sk.tokens)), ...config.lightTokens, ...sk.lightTokens };
    };
    const paintSkin = () => {
      const sk = SKINS[skin] || {};
      const type = { ...config.type, ...sk.type, faces: [...(config.type?.faces || []), ...(sk.type?.faces || [])] };
      const tc = typeCss(type);
      if (typeEl.textContent !== tc.faces) typeEl.textContent = tc.faces;
      typeVarsEl.textContent = tc.rules;
      const skinCss = typeof sk.css === "string" ? sk.css : "";
      if (skinCssEl.textContent !== skinCss) skinCssEl.textContent = skinCss;
      const root = document.documentElement;
      for (const k of tokenKeys) root.style.removeProperty(k);
      const tokens = tokensFor(sk, MODE);
      tokenKeys = Object.keys(tokens).filter(k => k.startsWith("--"));
      for (const k of tokenKeys) root.style.setProperty(k, String(tokens[k]));
      if (skin) root.dataset.skin = skin;
      FONTS = null;
      sfx.theme?.(sk.sound || {});
    };
    paintSkin();
    // Loader: index.html paints #cracktro-loader before any script runs. config.loader false removes it at once;
    // otherwise { fade, hold, tokens } set its fade-out (ms), the minimum time it shows since navigation (ms) and
    // --ld-* overrides. Each skin's --ld-* colours (its first band's base, its --ui-accent, then tokens and the
    // skin's loader field) are saved in localStorage aw-loader, so the next visit's first paint matches the skin.
    const LOADER = config.loader === false ? false : config.loader || {};
    const loaderTokens = (sk, prefLight) => {
      const mode = modeFor(sk, prefLight);
      const th = resolveTheme(slides[0].group, sk, mode);
      const accent = tokensFor(sk, mode)["--ui-accent"];
      return {
        "--ld-bg": `rgb(${(th.base || DEFAULT_THEME.base).join(",")})`,
        ...(th.light ? { "--ld-fg": "#1f2328", "--ld-muted": "#59636e", "--ld-track": "#1f232826" } : { "--ld-fg": "#f0f6fc", "--ld-muted": "#9198a1", "--ld-track": "#ffffff1f" }),
        ...(accent ? { "--ld-accent": String(accent) } : {}),
        ...LOADER.tokens,
        ...sk.loader,
      };
    };
    const dismissLoader = () => {
      const el = document.getElementById("cracktro-loader");
      if (!el) return;
      if (LOADER === false || readingMode) return el.remove();
      try {
        // scheme "auto" saves both schemes' maps (aw-loader-dark, aw-loader-light): index.html's head script copies the
        // viewer's into aw-loader before the loader reads it.
        const save = (key, prefLight) => {
          const skins = Object.fromEntries((SKIN_NAMES.length ? SKIN_NAMES : [""]).map(n => [n, loaderTokens(SKINS[n] || {}, prefLight)]));
          const map = JSON.stringify({ default: SKIN_DEFAULT, skins });
          if (localStorage.getItem(key) !== map) localStorage.setItem(key, map);
        };
        save(storeKey("aw-loader"), prefLightNow());
        if (SCHEME === "auto") for (const m of ["dark", "light"]) save(storeKey(`aw-loader-${m}`), m === "light");
      } catch {}
      const fade = reducedMotion() ? 0 : Math.max(0, LOADER.fade ?? 400);
      const hold = Math.max(0, (LOADER.hold ?? 0) - performance.now());
      // Two frames: the stage has painted under the loader before it starts to fade.
      requestAnimationFrame(() =>
        requestAnimationFrame(() =>
          setTimeout(() => {
            el.style.setProperty("--ld-fade", `${fade}ms`);
            el.dataset.state = "done";
            el.setAttribute("aria-busy", "false");
            setTimeout(() => el.remove(), fade);
          }, hold)
        )
      );
    };
    const canvas = h("canvas", { class: "bg" });

    // Rows follow each group's first appearance, so a slide joins its band wherever its code sits.
    /** @type {CracktroDeck.Row[]} */
    const rows = [];
    for (const s of slides) {
      const row = rows.find(r => r.group === s.group);
      if (row) row.items.push(s);
      else {
        /** @type {any} */
        const newRow = { group: s.group, items: [s] };
        rows.push(newRow);
      }
    }
    // config.last names the group that closes the deck (e.g. a finale), wherever its slides sit.
    const lastAt = last == null ? -1 : rows.findIndex(r => r.group === last);
    if (lastAt >= 0) rows.push(...rows.splice(lastAt, 1));
    if (placement.bands) {
      const order = new Map(placement.bands.map((group, i) => [group, i]));
      rows.sort((a, b) => (order.get(a.group) ?? order.size) - (order.get(b.group) ?? order.size));
    }
    // Columns (third level): a slide with `key` heads a vertical column of example slides that set `under: key`
    // (same group). Examples are numbered right after their parent; Up/Down walk the column, Left/Right the band.
    for (const r of rows) {
      const parentId = s => placements.get(s.id)?.parent;
      const isKid = s => !!(parentId(s) || s.under);
      const kids = r.items.filter(isKid);
      if (!kids.length) continue;
      r.items = r.items.flatMap(s => {
        if (isKid(s)) return [];
        const ks = kids.filter(k => parentId(k) ? parentId(k) === s.id : s.key && k.under === s.key);
        if (!ks.length) return [s];
        s.kids = ks;
        ks.forEach(k => (k.parent = s));
        return [s, ...ks];
      });
      const lost = kids.find(k => !k.parent);
      if (lost) throw new Error(`slide #${lost.id} has no parent "${parentId(lost) || lost.under}" in group "${r.group}"`);
    }
    // the column a slide belongs to (its head), or null
    const colOf = s => s.parent || (s.kids?.length ? s : null);
    // A slide's heading as one readable line (per-letter lines joined by spaces); the search index reuses it.
    const headingText = s => {
      const hd = s.el.querySelector("h1, h2, h3");
      const ls = hd ? [...hd.querySelectorAll(".line")] : [];
      return (ls.length ? ls.map(l => l.textContent).join(" ") : hd?.textContent || "")
        .replace(/\s+/g, " ")
        .replace(/ ([,.])/g, "$1")
        .trim();
    };
    // Compact labels for the slide map and share picker.
    const label = s => {
      const t = headingText(s);
      const k = s.el.querySelector(".kicker")?.textContent.trim();
      return t.length > 32 && k ? k : t;
    };
    {
      const parts = rows.filter(r => BANDS[r.group]);
      let num = 1;
      for (const r of rows) {
        if (BANDS[r.group]) num++;
        r.first = num;
        num += r.items.length;
      }
      for (const r of parts) {
        resetIndex();
        const { title, subtitle: sub, kicker, question, icon, chapters: authoredChapters } = BANDS[r.group],
          part = parts.indexOf(r) + 1,
          c = THEME[r.group].accent,
          tops = r.items.filter(s => !s.parent);
        const map = h(
          "div",
          { class: "bh-map", "aria-hidden": "true" },
          rows.map((o, i) =>
            h(
              "div",
              { class: `bh-mrow${o === r ? " on" : ""}`, "--i": i },
              h("span", { class: "bh-ml" }, BANDS[o.group]?.kicker || rowName(o.group)),
              BANDS[o.group] ? h("i", { class: "hd" }) : null,
              o.items.filter(s => !s.parent).map(() => h("i"))
            )
          )
        );
        const tile = (s, i) => {
          const n = r.first + r.items.indexOf(s);
          const heading = headingText(s) || s.el.querySelector(".kicker")?.textContent.trim() || "";
          return h(
            "li",
            { "--i": i, "data-go": n - 1, title: `${heading} (type ${n}, Enter)` },
            h("span", { class: "bh-n" }, String(n).padStart(2, "0"), s.kids ? h("span", { class: "bh-k", title: `${s.kids.length} examples below` }, `↓ ${s.kids.length}`) : null),
            h("span", { class: "bh-t" }, heading)
          );
        };
        const positions = chapterPositions.get(r.group);
        let chapters = positions && authoredChapters
          ? tops.length < 2 ? undefined : authoredChapters.slice(0, Math.min(tops.length, positions.length))
          : authoredChapters;
        let starts = chapters?.map(([id], i) => positions
          ? Math.min(positions[i], tops.length - chapters.length + i)
          : tops.findIndex(s => s.id === id)) ?? [];
        if (chapters) {
          const ordered = chapters.map((chapter, i) => ({ chapter, start: starts[i] })).sort((a, b) => a.start - b.start);
          chapters = ordered.map(({ chapter }) => chapter);
          starts = ordered.map(({ start }) => start);
        }
        if (chapters && (starts[0] !== 0 || starts.some((at, i) => i > 0 && at <= starts[i - 1])))
          throw new Error(`CracktroDeck.create: bands.${r.group}.chapters must start at the first main-line slide and follow slide order`);
        const cue = chapters ? h("p", { class: "bh-step-cue" }) : null;
        const agenda = chapters
          ? h("div", { class: "bh-row chapters" }, chapters.map(([, caption], i) =>
              h("section", { class: "bh-chapter", "data-step": i }, h("h3", {}, caption),
                h("ol", {}, tops.slice(starts[i], starts[i + 1]).map(tile)))), cue)
          : h("ol", { class: `bh-row${tops.length > 8 ? " many" : ""}${tops.length > 14 ? " lots" : ""}` }, tops.map(tile));
        r.header = {
          group: r.group,
          id: BANDS[r.group].id,
          header: true,
          notes: `What: ${PROTO[r.group] ? `Research prototype: ${PROTO[r.group]}. ` : ""}The ${title} section map shows topic tiles; a down-arrow badge marks worked examples.\nWhy: ${[sub, question].filter(Boolean).map(t => (/[.?!]$/.test(t) ? t : `${t}.`)).join(" ") || `${title}.`}\nWhen: Use this map to choose a topic, then open a tile or follow its examples.`,
          el: h(
            "section",
            { class: `slide bh${tops.length > 8 ? " bh-many" : ""}`, "--bh": c[0], "--bh2": c[2] },
            h(
              "div",
              { class: "bh-head" },
              h(
                "div",
                { class: "kicker" },
                icon ? h("span", { class: "bh-ic", "aria-hidden": "true" }, deckIcon(icon)) : null,
                `Part ${String(part).padStart(2, "0")} / ${String(parts.length).padStart(2, "0")}`,
                kicker ? h("span", { class: "bh-kt" }, kicker) : null
              ),
              h(
                "h2",
                {},
                title.split(/\s+/).flatMap((w, i) => (i ? [" ", letters(w, "l-grad")] : [letters(w, "l-grad")]))
              ),
              sub ? h("p", { class: "bh-sub" }, sub) : null,
              question ? h("p", { class: "bh-q" }, question) : null
            ),
            map, agenda
          ),
        };
        if (chapters && cue) {
          const controls = reveal(agenda, chapters.length - 1, {
            onStep: i => { cue.textContent = chapters[i + 1] ? `→ ${chapters[i + 1][1]}` : "→ Enter this band"; },
          });
          Object.assign(r.header, controls);
        }
      }
      slides.length = 0;
      rows.forEach((r, ri) => {
        r.start = slides.length;
        (r.header ? [r.header, ...r.items] : r.items).forEach((s, i) => {
          s.band = ri;
          s.step = i;
          s.red = !!THEME[s.group].red;
          if (PROTO[s.group]) s.el.append(h("div", { class: "proto", "aria-label": `Research prototype: ${PROTO[s.group]}` }, h("i"), h("b", {}, "Research prototype"), h("span", {}, PROTO[s.group])));
          else if (s.experimental) s.el.append(h("div", { class: "xbadge", "aria-label": `Experimental: ${s.experimental}` }, "Experimental", h("span", {}, s.experimental)));
          if (s.evidence) {
            const b = evidence(s.evidence);
            b.classList.add("cr-evb-slot");
            b.removeAttribute("aria-label");
            b.append("Evidence");
            if (PROTO[s.group] || s.experimental) b.classList.add("cr-evb-low");
            s.el.append(b);
          }
          slides.push(s);
        });
      });
    }
    // Stable link ids (#id): a slide's own `id`, else a slug of its heading, so shared links survive reordering.
    // A rename changes the slug; pin the old link by setting `id` on the slide. Duplicates get -2, -3, ...
    {
      const slug = t =>
        t
          .normalize("NFKD")
          .replace(/[\u0300-\u036f]/g, "")
          .toLowerCase()
          .replace(/ı/g, "i")
          .replace(/['’]/g, "")
          .replace(/&/g, " and ")
          .replace(/[^a-z0-9]+/g, "-")
          .replace(/^-+|-+$/g, "");
      const seen = new Set();
      for (const s of slides) {
        const base = s.id || slug(headingText(s)) || slug(String(s.group)) || "slide";
        let id = base;
        for (let k = 2; seen.has(id); k++) id = `${base}-${k}`;
        if (id !== base && lockRules.has(base)) throw new Error(`CracktroDeck: duplicate locked slide id #${base}`);
        seen.add(id);
        s.id = id;
      }
    }
    let learningStorage = null;
    try { learningStorage = localStorage; } catch {}
    const publishedReading = config.captions?.reading || window.CracktroReading;
    // Append after band placement and ID assignment so authored links and slide numbers stay stable.
    let autoBibliography = -1;
    if (slides.some((_, n) => citations(n).length) && !slides.some(s => publishedReading?.[s.id]?.bibliographyIndex)) {
      let id = "bibliography";
      for (let k = 2; slides.some(s => s.id === id) || Object.hasOwn(publishedReading, id); k++) id = `bibliography-${k}`;
      const row = rows.at(-1);
      const appendix = {
        id, group: row.group, band: rows.length - 1, step: slides.length - row.start,
        el: h("section", { class: "slide cr-bib-auto" },
          h("header", {}, h("h2", {}, "Bibliography"),
            h("nav", { "data-bibliography-downloads": "", "aria-label": "Citation downloads" })),
          h("div", { "data-bibliography-index": "" })),
      };
      autoBibliography = slides.length;
      row.items.push(appendix);
      slides.push(appendix);
    }
    const learner = createLearning(slides.map(slide => ({ id: slide.id, learning: publishedReading?.[slide.id]?.learning })), learningStorage, `cracktro-learning:${location.pathname}`);
    // Deprecated: a slide-level `evidence` field still renders its top-right button, but evidence belongs on the flow
    // node that represents its source, so the proof opens in context.
    {
      const old = slides.filter(s => s.evidence).map(s => `#${s.id}`);
      if (old.length)
        console.warn(
          `CracktroDeck: the slide \`evidence\` field is deprecated (${old.join(", ")}); pass \`evidence\` to the aw.agent, person or aw.box node that represents the source, or place CracktroDeck.evidence(cfg) beside the claim`,
        );
    }

    const lockedIds = new Set([...locks.keys()].map(s => s.id));
    if (requiredSlides.size) {
      const ids = new Set(slides.map(s => s.id));
      const checked = new Set(), path = new Set();
      const check = id => {
        if (path.has(id)) throw new Error(`CracktroDeck: circular slide lock at #${id}`);
        if (checked.has(id)) return;
        if (!ids.has(id)) throw new Error(`CracktroDeck: slide lock requires unknown slide #${id}`);
        path.add(id);
        lockRules.get(id)?.afterSlides.forEach(check);
        path.delete(id);
        checked.add(id);
      };
      requiredSlides.forEach(check);
    }
    const stage = h(
      "div",
      { class: "stage" },
      slides.map(s => s.el)
    );
    if (EMBED) {
      // an embedded slide takes no clicks, focus or keys: it is an illustration, not a deck
      stage.inert = true;
      document.body.classList.add("embed");
    }
    if (PRESENTER) document.body.classList.add("presenter");
    const progress = h("div", { class: "progress" });
    // the dots are a mini-map of the table: one row of dots per band. They are a pointer shortcut only, kept out of the
    // Tab order and accessibility tree (39 tiny stops between the slide and the dock); the slide map (G), search (/)
    // and typed slide numbers are their keyboard and screen-reader equivalents.
    const dotBtns = slides.map((s, i) =>
      h("button", {
        class: s.header ? "hd" : s.parent ? "sub" : s.kids ? "col" : "",
        tabindex: "-1",
        "aria-label": `Slide ${i + 1}`,
        title: `Slide ${i + 1} (type ${i + 1}, Enter)`,
        onmousedown: e => e.preventDefault(),
        onclick: e => {
          e.stopPropagation();
          go(i);
        },
      })
    );
    const dots = h(
      "div",
      { class: "dots", "aria-hidden": "true" },
      rows.map(r => h("div", { class: "drow", title: rowName(r.group) }, dotBtns.slice(r.start, r.start + (r.header ? 1 : 0) + r.items.length)))
    );
    const arrowBtn = (label, key, keys, d, fn) => {
      const b = h("button", {
        "aria-label": label,
        "aria-keyshortcuts": keys,
        title: `${label} (${key})`,
        onclick: e => {
          e.stopPropagation();
          fn();
        },
      });
      b.append(strokeIcon({ "stroke-width": 2.5 }, path(d)));
      b._nav = fn;
      return b;
    };
    const lineStartBtn = arrowBtn("First slide of the band", "Shift+Home", "Shift+Home", "M5 5v14M13 6l-6 6 6 6M20 6l-6 6 6 6", () => lineStart());
    const bandPrevBtn = arrowBtn("Previous band", "PgUp or Shift+↑", "PageUp Shift+ArrowUp", "M6 5v14M18 6l-7 6 7 6", () => band(-1));
    const prevBtn = arrowBtn("Previous slide", "⌘/Alt+←", "Meta+ArrowLeft Alt+ArrowLeft", "M15 5l-7 7 7 7", () => prev());
    const nextBtn = arrowBtn("Next slide", "⌘/Alt+→", "Meta+ArrowRight Alt+ArrowRight", "M9 5l7 7-7 7", () => next());
    const bandNextBtn = arrowBtn("Next band", "PgDn or Shift+↓", "PageDown Shift+ArrowDown", "M18 5v14M6 6l7 6-7 6", () => band(1));
    // In-slide step buttons, shown for a slide with stepNav: true (its content keeps ←/→ once focused, e.g. a graph):
    // the same steps as ← and →, disabled at either end so they never change slide.
    const stepPrevBtn = arrowBtn("Previous step", "←", "ArrowLeft", "M16 6L7 12l9 6z", () => stepPrev());
    const stepNextBtn = arrowBtn("Next step", "→", "ArrowRight", "M8 6l9 6-9 6z", () => stepNext());
    stepPrevBtn.hidden = stepNextBtn.hidden = true;
    const arrows = h("div", { class: "arrows" }, lineStartBtn, bandPrevBtn, prevBtn, stepPrevBtn, stepNextBtn, nextBtn, bandNextBtn);
    // In-slide step indicator: a slide's optional steps() returns [done, total], the → presses it consumes from its
    // start and how many have run, so the presenter sees whether → steps inside the slide or moves to the next one.
    // Polled once a frame after tick (time-driven slides advance on their own); the DOM changes only when it does.
    const stp = h("div", { class: "stp", role: "img" });
    let stpKey = "",
      stpText = "";
    const STP_PIPS = 12;
    function slideSteps() {
      const s = slides[cur]?.steps?.();
      const total = s ? Math.max(0, Math.floor(+s[1]) || 0) : 0;
      return total ? [Math.max(0, Math.min(total, Math.floor(+s[0]) || 0)), total] : null;
    }
    function paintSteps() {
      const s = lobby ? null : slideSteps();
      const key = s ? `${cur}:${s[0]}/${s[1]}` : "";
      if (key === stpKey) return;
      stpKey = key;
      paintCitations(cur, s?.[0] || 0);
      const nav = !!(s && slides[cur]?.stepNav);
      document.body.classList.toggle("step-nav", nav);
      stepPrevBtn.hidden = stepNextBtn.hidden = !nav;
      stepPrevBtn.disabled = !s || s[0] <= 0;
      stepNextBtn.disabled = !s || s[0] >= s[1];
      stp.classList.toggle("on", !!s);
      stp.classList.toggle("end", !!s && s[0] >= s[1]);
      stpText = !s ? "" : s[0] >= s[1] ? `Last step shown (${s[1]} of ${s[1]}) · → next slide` : `Step ${s[0]} of ${s[1]} shown · → runs the next step`;
      if (!s) {
        stp.replaceChildren();
        stp.removeAttribute("aria-label");
      } else {
        const [done, total] = s;
        stp.replaceChildren(...(total > STP_PIPS ? [`${done}/${total}`] : Array.from({ length: total }, (_, i) => h("i", { class: i < done ? "d" : "" }))));
        stp.setAttribute("aria-label", stpText);
        stp.title = stpText;
      }
      if (PRESENTER) paintPresenterSteps(s);
    }
    // Column button (dock): shown on a column's head and its examples. On the head it is lit with a bouncing
    // arrow and the example count, so the audience knows there is a line below; it steps down the column and,
    // on the last example, turns into an up arrow back to the pattern.
    const vnb = h("button", { class: "vnb" });
    vnb.addEventListener("click", e => {
      e.stopPropagation();
      vnb._nav?.();
    });
    for (const t of ["touchstart", "touchend"]) vnb.addEventListener(t, e => e.stopPropagation(), { passive: true });
    // Taps on the arrows navigate on touchend and cancel the default action, so Safari neither
    // double-tap zooms nor synthesizes a second click, and the window swipe handlers never see them.
    let arrowTouchAt = 0;
    arrows.addEventListener("touchstart", e => e.stopPropagation(), { passive: true });
    arrows.addEventListener("touchmove", e => e.stopPropagation(), { passive: true });
    arrows.addEventListener("touchcancel", e => e.stopPropagation());
    arrows.addEventListener(
      "touchend",
      e => {
        e.stopPropagation();
        if (e.cancelable) e.preventDefault();
        arrowTouchAt = Date.now();
        const b = e.target.closest?.("button"),
          t = e.changedTouches[0];
        if (!b || b.disabled || !t) return;
        const r = b.getBoundingClientRect();
        if (t.clientX >= r.left && t.clientX <= r.right && t.clientY >= r.top && t.clientY <= r.bottom) b._nav();
      },
      { passive: false }
    );
    arrows.addEventListener("click", e => Date.now() - arrowTouchAt < 700 && e.detail > 0 && (e.stopPropagation(), e.preventDefault()), true);
    arrows.addEventListener("click", e => e.stopPropagation());
    const snd = h("button", {
      class: "snd",
      "aria-label": "Toggle sound (M)",
      "aria-keyshortcuts": "M",
      "aria-pressed": "false",
      title: "Sound on/off (M)",
      onclick: e => {
        e.stopPropagation();
        toggleSound();
      },
    });
    snd.append(strokeIcon({}, path("M4 9h4l5-4v14l-5-4H4z", { fill: "currentColor" }),
      svgElement("g", { class: "waves" }, path("M16 9a4 4 0 0 1 0 6"), path("M18.5 6.5a7.5 7.5 0 0 1 0 11")),
      svgElement("g", { class: "x" }, path("M16.5 9.5l5 5M21.5 9.5l-5 5"))));
    // search sits left of the sound toggle and opens the full-screen slide search (see ---------- search ----------)
    const fzBtn = h("button", {
      class: "fzb",
      "aria-label": "Search slides (/)",
      "aria-keyshortcuts": "/ Control+K Meta+K",
      "aria-haspopup": "dialog",
      title: "Search slides (/)",
      onclick: e => {
        e.stopPropagation();
        openSearch();
      },
    });
    fzBtn.append(strokeIcon({}, svgElement("circle", { cx: 10.5, cy: 10.5, r: 6 }), path("M15 15l5.5 5.5")));
    const accessibilityLauncher = PRESENTER || EMBED ? null : h("button", {
      class: "ct-a11y-launch", type: "button", "aria-haspopup": "dialog", "aria-controls": "cracktro-a11y",
      title: "Open accessibility settings (Enter or Space)", onclick: () => accessibility.showModal(),
    }, "Accessibility settings");
    const smBtn = h("button", {
      class: "smb",
      type: "button",
      "aria-label": "Slide map",
      "aria-keyshortcuts": "G",
      "aria-haspopup": "dialog",
      title: "Open the slide map (G)",
      onclick: e => {
        e.stopPropagation();
        openMap();
      },
    });
    smBtn.append(strokeIcon({ "aria-hidden": "true" }, [4, 10, 16].flatMap(y =>
      (y === 10 ? [3.5, 10] : [3.5, 10, 16.5]).map(x => svgElement("rect", { x, y, width: x === 16.5 ? 4 : 5, height: 4, rx: 1 })))));
    const notes = h("aside", { class: "notes", id: "speaker-notes", "aria-label": "Speaker notes", "aria-live": "polite", tabindex: "0" });
    const notesBtn = h("button", {
      class: "ntb",
      type: "button",
      "aria-label": "Toggle speaker notes (N)",
      "aria-keyshortcuts": "N",
      "aria-controls": "speaker-notes",
      "aria-pressed": "false",
      title: "Speaker notes on/off (N)",
      onclick: e => {
        e.stopPropagation();
        toggleNotes();
      },
    });
    notesBtn.append(strokeIcon({}, svgElement("rect", { x: 4, y: 3, width: 16, height: 18, rx: 2 }), path("M8 8h8M8 12h8M8 16h5")));
    // Notes whose every line is "Label: text" (the What/Why/When convention) render as labelled cue blocks;
    // anything else stays plain text. Built with text nodes only, so notes are never parsed as HTML.
    function renderNotes(text, el, n) {
      const lines = text.split("\n").filter(l => l.trim());
      const cues = lines.map(l => /^([A-Z][A-Za-z]{0,15}):\s+(\S.*)$/.exec(l.trim()));
      if (!cues.length || cues.some(c => !c)) el.textContent = text;
      else el.replaceChildren(...cues.map(([, k, v]) => h("p", { class: "cue" }, h("span", { class: "cue-k" }, `${k}:`), " ", v)));
      if (citations(n).length) el.append(sourceList(n));
    }
    function toggleNotes() {
      const visible = notes.classList.toggle("on");
      notesBtn.setAttribute("aria-pressed", String(visible));
      if (!visible && notes.contains(document.activeElement)) notesBtn.focus();
    }
    for (const t of ["touchstart", "touchend"]) notes.addEventListener(t, e => e.stopPropagation(), { passive: true });
    // kiosk mode (K): rotates the visible main-line slides in fullscreen; the same dock button stops it
    const ksb = h("button", {
      class: "ksb",
      "aria-pressed": "false",
      onclick: e => {
        e.stopPropagation();
        setKiosk(!kiosk);
      },
    });
    // workflow wizard (W): a full-screen dialog owned by config.wizard (wizard.js); the runtime only opens it
    const wizard = config.wizard || null;
    const wizOpen = () => !!wizard?.isOpen?.();
    const wzBtn = wizard
      ? h("button", {
          class: "wzb",
          type: "button",
          "aria-label": `${wizard.title || "Wizard"} (W)`,
          "aria-keyshortcuts": "W",
          title: `${wizard.title || "Wizard"} (W)`,
          onclick: e => {
            e.stopPropagation();
            openWizard();
          },
        })
      : null;
    if (wzBtn)
      wzBtn.append(strokeIcon({}, path("M3 5.5C5.5 4 8.5 4 12 6c3.5-2 6.5-2 9-.5V19c-2.5-1.5-5.5-1.5-9 .5-3.5-2-6.5-2-9-.5z"), path("M12 6v13.5")));
    function openWizard() {
      if (!wizard || wizOpen()) return;
      if (fz.open) fz.close();
      if (smp.open) smp.close();
      if (kiosk) setKiosk(false);
      wizard.open({ sound: sfx });
    }
    for (const t of ["touchstart", "touchend"]) wzBtn?.addEventListener(t, e => e.stopPropagation(), { passive: true });
    // share (S): a dialog that builds a deep link (see ---------- share ----------)
    const shBtn = h("button", {
      class: "shb",
      type: "button",
      "aria-label": "Share a link (S)",
      "aria-keyshortcuts": "S",
      "aria-haspopup": "dialog",
      title: "Share a link: kiosk, sound, tour, CC, voice (S)",
      onclick: e => {
        e.stopPropagation();
        openShare();
      },
    });
    shBtn.append(strokeIcon({}, path("M12 14V3M7.5 7.5 12 3l4.5 4.5"), path("M8 10H6a2 2 0 0 0-2 2v7a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2v-7a2 2 0 0 0-2-2h-2")));
    for (const t of ["touchstart", "touchend"]) shBtn.addEventListener(t, e => e.stopPropagation(), { passive: true });
    // animations (Q): sits left of share; pressed while animations play
    // closed captioning (C, CC): kiosk mode as a captioned news TV; its dock button shows only while kiosk mode runs
    const ccb = h("button", {
      class: "ccb",
      "aria-pressed": "false",
      "aria-keyshortcuts": "C",
      onclick: e => {
        e.stopPropagation();
        toggleCap();
      },
    });
    ccb.append(strokeIcon({}, svgElement("rect", { x: 2, y: 5, width: 20, height: 14, rx: 3 }), path("M10.5 10a2.5 2.5 0 1 0 0 4M17.5 10a2.5 2.5 0 1 0 0 4")));
    // voice (V): the caption lines read aloud in kiosk mode, from the recorded voice track (config.voice) where the
    // browser plays WebM/Opus, else with the browser's speech synthesis
    /** @type {any} */
    const TTS = typeof window.speechSynthesis?.speak === "function" && typeof window.SpeechSynthesisUtterance === "function" ? window.speechSynthesis : null;
    const VT = config.voice && typeof config.voice === "object" && config.voice.slides ? config.voice : null;
    const REC = !!VT && typeof window.Audio === "function" && !!new window.Audio().canPlayType?.('audio/webm; codecs="opus"');
    const VOICE = !!TTS || REC;
    const vcb = h("button", {
      class: "vcb",
      type: "button",
      "aria-pressed": "false",
      "aria-keyshortcuts": "V",
      onclick: e => {
        e.stopPropagation();
        toggleVoice();
      },
    });
    vcb.disabled = !VOICE;
    vcb.append(strokeIcon({}, svgElement("circle", { cx: 9, cy: 8, r: 3.5 }), path("M2.5 20a6.5 6.5 0 0 1 13 0"), path("M17 6.5a4 4 0 0 1 0 5M19.5 4a7.5 7.5 0 0 1 0 10")));
    // presenter view (P): opens the private presenter window; its dock button shows only while kiosk mode runs
    const pwb = h("button", {
      class: "pwb",
      type: "button",
      "aria-pressed": "false",
      "aria-keyshortcuts": "P",
      "aria-label": "Presenter view: notes, next slide and timer in a second window (P)",
      title: "Presenter view: notes, next slide and timer in a second window (P)",
      onclick: e => {
        e.stopPropagation();
        openPresenter();
      },
    });
    pwb.append(strokeIcon({}, svgElement("rect", { x: 2, y: 4, width: 13, height: 10, rx: 1.5 }), path("M6 18h5M8.5 14v4"), svgElement("rect", { x: 17, y: 4, width: 5, height: 14, rx: 1 }), path("M18.5 8h2M18.5 11h2")));
    for (const t of ["touchstart", "touchend"]) pwb.addEventListener(t, e => e.stopPropagation(), { passive: true });
    // break timer (Ctrl+3): a dock button beside share, kept in kiosk mode, which keeps running under the timer
    const tmb = h("button", {
      class: "tmb cr-dock-action",
      type: "button",
      "aria-haspopup": "dialog",
      "aria-keyshortcuts": "Control+3",
      "aria-label": "Break timer (Ctrl+3)",
      title: "Break timer (Ctrl+3)",
      onclick: e => {
        e.stopPropagation();
        openTimer();
      },
    });
    tmb.append(strokeIcon({}, svgElement("circle", { cx: 12, cy: 13, r: 8 }), path("M12 9v4l2.5 2.5M10 2h4M12 2v3")));
    for (const t of ["touchstart", "touchend"]) tmb.addEventListener(t, e => e.stopPropagation(), { passive: true });
    // tour pill (top right, only during a tour): the tour title and position open the map; × shows every slide again.
    // After a jump out of a tour it stays as a way back: it resumes the tour where it was left (B); × forgets it.
    const tourT = h("span", { class: "tourp-t" }),
      tourN = h("span", { class: "tourp-n" });
    const tourB = h(
      "button",
      {
        class: "tourp-b",
        type: "button",
        title: "Open the slide map (G)",
        "aria-keyshortcuts": "G",
        onclick: e => {
          e.stopPropagation();
          if (ret) resumeTour();
          else openMap();
        },
      },
      h("i", {}, "Tour"),
      tourT,
      tourN
    );
    const tourX = h(
      "button",
      {
        class: "tourp-x",
        type: "button",
        "aria-label": "Leave the tour and show all slides",
        title: "Show all slides (X)",
        "aria-keyshortcuts": "X",
        onclick: e => {
          e.stopPropagation();
          setView(null);
        },
      },
      "×"
    );
    const tourP = h("div", { class: "tourp" }, tourB, tourX);
    for (const t of ["touchstart", "touchend"]) tourP.addEventListener(t, e => e.stopPropagation(), { passive: true });

    // ---------- ink ----------
    // ZoomIt-style annotations, drawn like microsoft/streamer's paint tools (a white outline under a coloured stroke).
    // Ctrl+2 or a dock tool toggles draw mode, where a drag draws the chosen tool; anywhere, Ctrl+Shift+drag draws an
    // arrow and Ctrl+drag a box (⌘ works for Ctrl). An arrow starts at its head (press on the target) and drags out
    // its tail. Shapes live in stage units on each slide's own SVG layer, so they stay with the slide across
    // navigation. In draw mode R/G/B/O/Y/P pick the colour, E erases the slide, Ctrl+Z undoes; Esc (or the clear
    // button) erases the slide's drawings and leaves draw mode.
    // Zoom (Ctrl+1, ZoomIt) sits beside them and combines with drawing: it magnifies the stage around the pointer,
    // panning as it moves until a click fixes the view and enters draw mode (Ctrl+drag draws at once). The wheel and
    // +/- step the zoom. Esc leaves zoom first. Leaving zoom, as in ZoomIt, erases the arrows and boxes of the slide
    // and of any slide drawn on while zoomed.
    const INK = { r: "#f85149", g: "#3fb950", b: "#4493f8", o: "#ffa657", y: "#ffe135", p: "#db61a2" };
    let inkTool = null,
      inkColor = INK.y,
      inkDrag = null;
    const inkIcons = {
      arrow: () => path("M19 19 6 6M6 6h8M6 6v8"),
      box: () => svgElement("rect", { x: 4, y: 6, width: 16, height: 12, rx: 1 }),
      zoom: () => [svgElement("circle", { cx: 10.5, cy: 10.5, r: 6.5 }), path("m20 20-4.9-4.9M10.5 7.5v6M7.5 10.5h6")],
      clear: () => [path("M9 20h11"), path("M4.6 15.4 13.4 6.6a2 2 0 0 1 2.8 0l3.2 3.2a2 2 0 0 1 0 2.8L12 20H9.2z"), path("M9 11l5 5")],
    };
    const inkBtn = (cls, label, keys, title, icon, fn) => {
      const b = h("button", {
        class: `drb ${cls}`,
        type: "button",
        "aria-label": label,
        "aria-keyshortcuts": keys,
        title,
        onclick: e => {
          e.stopPropagation();
          fn();
        },
      });
      b.append(strokeIcon({}, icon()));
      for (const t of ["touchstart", "touchend"]) b.addEventListener(t, e => e.stopPropagation(), { passive: true });
      return b;
    };
    const arBtn = inkBtn("ar", "Draw arrows", "Control+2", "Draw arrows (Ctrl+2; Ctrl+Shift+drag anywhere)", inkIcons.arrow, () => setInk(inkTool === "arrow" ? null : "arrow"));
    const bxBtn = inkBtn("bx", "Draw boxes", "Control+2", "Draw boxes (Ctrl+drag anywhere)", inkIcons.box, () => setInk(inkTool === "box" ? null : "box"));
    const zmBtn = inkBtn(
      "zm",
      "Zoom",
      "Control+1",
      "Zoom: magnify around the pointer, click to fix the view and draw, wheel changes the level (Ctrl+1)",
      inkIcons.zoom,
      () => setZoom(!zoomOn)
    );
    const clBtn = inkBtn("cl", "Clear drawings", "Escape", "Clear drawings (Esc)", inkIcons.clear, () => inkClear(true));
    // draw mode catches the pointer over the whole window (below the dock), so slides never see the drag
    const inkPad = h("div", { class: "ink-pad", "aria-hidden": "true" });
    for (const t of ["touchstart", "touchmove", "touchend"]) inkPad.addEventListener(t, e => e.stopPropagation(), { passive: true });
    function paintInk() {
      document.body.classList.toggle("inking", !!inkTool);
      document.documentElement.style.setProperty("--ink", inkColor);
      arBtn.setAttribute("aria-pressed", String(inkTool === "arrow"));
      bxBtn.setAttribute("aria-pressed", String(inkTool === "box"));
      zmBtn.setAttribute("aria-pressed", String(zoomOn));
      clBtn.classList.toggle("on", !!slides[cur]?.ink?.length);
      if (PRESENTER) for (const b of document.querySelectorAll(".cr-prv-ctl [data-ink]")) b.setAttribute("aria-pressed", String(inkTool === /** @type {HTMLElement} */ (b).dataset.ink));
    }
    function setInk(tool) {
      inkTool = tool;
      paintInk();
    }
    // zoom level and centre in stage units
    /** @type {[number, number]} */
    const ZOOM_LV = [1.25, 6];
    /** @type {(v: number, range: [number, number]) => number} */
    const clamp = (v, [lo, hi]) => Math.min(hi, Math.max(lo, v));
    let zoomOn = false,
      zoomFixed = false, // a click fixed the view: the pointer no longer pans it
      zoomInk = false, // that click entered draw mode, so leaving zoom leaves it too
      zoomDrawn = new Set(), // slides drawn on while zoomed, erased when zoom ends
      zoomLv = 2,
      zoomAt = [W / 2, H / 2],
      zoomT = null,
      fitS = 1,
      fitC = [innerWidth / 2, innerHeight / 2], // the stage centre in client px (the presenter window offsets it)
      ptr = null;
    // the stage's fitted transform, then the zoom about zoomAt (a fixed point: the slide under the pointer stays put)
    const stageXf = () => {
      const base = `scale(${fitS}) translate(-50%, -50%)`;
      if (!zoomOn) return base;
      const [x, y] = zoomAt.map(v => v.toFixed(1));
      return `${base} translate(${x}px, ${y}px) scale(${zoomLv.toFixed(3)}) translate(-${x}px, -${y}px)`;
    };
    function paintStage(ease) {
      if (ease) {
        stage.classList.add("zt");
        clearTimeout(zoomT);
        zoomT = setTimeout(() => stage.classList.remove("zt"), 320);
      }
      stage.style.transform = stageXf();
    }
    // the pointer (client px) in stage units of the unzoomed, fitted stage, kept on the slide
    /** @type {(p: number[]) => [number, number]} */
    const zoomFrom = ([cx, cy]) => [clamp((cx - fitC[0]) / fitS + W / 2, [0, W]), clamp((cy - fitC[1]) / fitS + H / 2, [0, H])];
    function setZoom(on) {
      on = !!on && !inkBlocked();
      if (on === zoomOn) return;
      zoomOn = on;
      zoomFixed = false;
      if (!on) {
        if (inkDrag) {
          inkDrag.g.remove();
          inkSync(inkDrag.s);
          inkDrag = null;
        }
        for (const s of new Set([slides[cur], ...zoomDrawn])) inkWipe(s);
        zoomDrawn.clear();
        if (zoomInk) setInk(null);
        else paintInk();
      }
      zoomInk = false;
      document.body.classList.toggle("zooming", on);
      if (on && ptr) zoomAt = zoomFrom(ptr);
      zmBtn.setAttribute("aria-pressed", String(zoomOn));
      paintStage(true);
    }
    function zoomBy(f, ease) {
      zoomLv = clamp(zoomLv * f, ZOOM_LV);
      paintStage(ease);
    }
    addEventListener(
      "pointermove",
      e => {
        ptr = [e.clientX, e.clientY];
        // a fixed view or a drag in progress keeps the view still, so the shape stays under the pointer
        if (zoomOn && !zoomFixed && !inkDrag) {
          zoomAt = zoomFrom(ptr);
          paintStage(false);
        }
      },
      { passive: true }
    );
    addEventListener(
      "wheel",
      e => {
        if (!zoomOn || e.ctrlKey || inkBlocked() || /** @type {Element} */ (e.target).closest?.(".cr-notes, dialog:modal")) return;
        e.preventDefault();
        zoomBy(Math.exp(-Math.max(-1, Math.min(1, e.deltaY / 100)) * 0.12), false);
      },
      { passive: false }
    );
    // a slide's drawing layer, created on first use
    function inkLayer(s) {
      if (!s.inkEl) {
        s.inkEl = document.createElementNS("http://www.w3.org/2000/svg", "svg");
        s.inkEl.setAttribute("class", "cr-ink");
        s.inkEl.setAttribute("viewBox", `0 0 ${W} ${H}`);
        s.inkEl.setAttribute("aria-hidden", "true");
        s.el.append(s.inkEl);
        s.ink = [];
      }
      return s.inkEl;
    }
    // one shape: [tool, colour, x1, y1, x2, y2], drawn as a thin white outline then the colour
    function inkShape(g, [tool, color, x1, y1, x2, y2]) {
      const NS = "http://www.w3.org/2000/svg";
      let d, w;
      if (tool === "arrow") {
        // head at (x1, y1), the press point; the tail follows the pointer
        const len = Math.hypot(x2 - x1, y2 - y1) || 1,
          ux = (x2 - x1) / len,
          uy = (y2 - y1) / len,
          size = W / 30,
          wx = size / 1.61;
        const p = (a, b) => `${(x1 + ux * a - uy * b).toFixed(1)} ${(y1 + uy * a + ux * b).toFixed(1)}`;
        d = `M${x2.toFixed(1)} ${y2.toFixed(1)}L${p(0, 0)}M${p(size, wx)}L${p(0, 0)}L${p(size, -wx)}`;
        w = [W / 160, W / 240];
      } else {
        const [l, t, r, b] = [Math.min(x1, x2), Math.min(y1, y2), Math.max(x1, x2), Math.max(y1, y2)].map(v => v.toFixed(1));
        d = `M${l} ${t}H${r}V${b}H${l}Z`;
        w = [W / 160, W / 240];
      }
      g.replaceChildren(
        ...[
          ["#ffffff", w[0]],
          [color, w[1]],
        ].map(([stroke, sw]) => {
          const path = document.createElementNS(NS, "path");
          path.setAttribute("d", d);
          path.setAttribute("stroke", String(stroke));
          path.setAttribute("stroke-width", sw.toFixed(1));
          return path;
        })
      );
    }
    // client pixels to stage units (the stage is a scaled W x H frame)
    const inkAt = e => {
      const r = stage.getBoundingClientRect();
      return [((e.clientX - r.left) * W) / r.width, ((e.clientY - r.top) * H) / r.height];
    };
    function inkStart(e, tool) {
      const s = slides[cur],
        layer = inkLayer(s),
        [x, y] = inkAt(e),
        g = document.createElementNS("http://www.w3.org/2000/svg", "g");
      e.preventDefault();
      e.stopPropagation();
      layer.append(g);
      inkDrag = { id: e.pointerId, s, g, shape: [tool, inkColor, x, y, x, y], el: e.currentTarget };
      try {
        e.currentTarget.setPointerCapture(e.pointerId);
      } catch {}
    }
    function inkMove(e) {
      if (!inkDrag || e.pointerId !== inkDrag.id) return;
      e.preventDefault();
      const [x, y] = inkAt(e);
      inkDrag.shape[4] = x;
      inkDrag.shape[5] = y;
      inkShape(inkDrag.g, inkDrag.shape);
      inkLive();
    }
    function inkEnd(e) {
      if (!inkDrag || e.pointerId !== inkDrag.id) return;
      const { s, g, shape } = inkDrag;
      inkDrag = null;
      // a click (no real drag) or a cancelled pointer leaves nothing behind
      if (e.type === "pointercancel" || Math.hypot(shape[4] - shape[2], shape[5] - shape[3]) < 8) g.remove();
      else {
        g._shape = shape;
        s.ink.push(g);
        if (zoomOn) zoomDrawn.add(s);
      }
      paintInk();
      inkSync(s);
    }
    const inkBlocked = () => kiosk || lobby || fz.open || smp.open || accessibility.open || shr.open || tmr.open || wizOpen() || evdOpen();
    inkPad.addEventListener("pointerdown", e => {
      if (e.button !== 0 || inkBlocked()) return;
      const ctl = e.ctrlKey || e.metaKey;
      // ZoomIt: while zoomed, the first click fixes the view and enters draw mode; Ctrl+drag fixes it and draws
      if (zoomOn && !zoomFixed) {
        zoomFixed = true;
        if (!ctl) {
          e.preventDefault();
          e.stopPropagation();
          if (!inkTool) {
            zoomInk = true;
            setInk("arrow");
          }
          return;
        }
      }
      if (!ctl && !inkTool) return;
      inkStart(e, ctl ? (e.shiftKey ? "arrow" : "box") : inkTool);
    });
    // ZoomIt gestures without draw mode: Ctrl+Shift+drag draws an arrow, Ctrl+drag a box
    stage.addEventListener(
      "pointerdown",
      e => {
        if (e.button !== 0 || !(e.ctrlKey || e.metaKey) || e.altKey || inkBlocked()) return;
        inkStart(e, e.shiftKey ? "arrow" : "box");
      },
      true
    );
    for (const el of [inkPad, stage]) {
      el.addEventListener("pointermove", inkMove);
      el.addEventListener("pointerup", inkEnd);
      el.addEventListener("pointercancel", inkEnd);
    }
    // Ctrl+click on macOS opens the context menu; on the stage it starts a box instead
    stage.addEventListener("contextmenu", e => e.ctrlKey && e.preventDefault());
    // erase one slide's drawings and tell a linked window
    function inkWipe(s) {
      if (!s?.ink?.length) return;
      s.ink.forEach(g => g.remove());
      s.ink.length = 0;
      inkSync(s);
    }
    function inkClear(leave) {
      const s = slides[cur];
      if (s?.ink?.length) {
        s.ink.forEach(g => g.remove());
        s.ink.length = 0;
      }
      if (leave) inkTool = null;
      paintInk();
      if (s) inkSync(s);
    }
    // Draw keys (before the slide's own keys); returns true when the key was used.
    function inkKey(e) {
      if (inkBlocked() || e.target.closest?.("input, textarea, select, [contenteditable]")) return false;
      const k = e.key.toLowerCase();
      if (e.ctrlKey && !e.altKey && !e.metaKey && (e.code === "Digit2" || e.key === "2")) {
        setInk(inkTool ? null : "arrow");
        return true;
      }
      if (e.ctrlKey && !e.altKey && !e.metaKey && (e.code === "Digit1" || e.key === "1")) {
        setZoom(!zoomOn);
        return true;
      }
      const s = slides[cur];
      if (inkTool && (e.ctrlKey || e.metaKey) && !e.altKey && k === "z") {
        s.ink?.pop()?.remove();
        paintInk();
        inkSync(s);
        return true;
      }
      if (e.ctrlKey || e.metaKey || e.altKey) return false;
      if (zoomOn && (e.key === "+" || e.key === "=" || e.key === "-" || e.key === "_")) {
        zoomBy(e.key === "+" || e.key === "=" ? 1.25 : 0.8, true);
        return true;
      }
      // Escape leaves zoom first (leaving zoom erases its drawings)
      if (e.key === "Escape" && zoomOn) {
        setZoom(false);
        return true;
      }
      if (inkTool && INK[k] && !e.shiftKey) {
        inkColor = INK[k];
        paintInk();
        return true;
      }
      if (inkTool && k === "e") {
        inkClear(false);
        return true;
      }
      // Escape clears the slide and leaves draw mode; outside draw mode, kiosk and open notes take it first
      if (e.key === "Escape" && (inkTool || (!kiosk && !notes.classList.contains("on") && s.ink?.length))) {
        inkClear(true);
        return true;
      }
      return false;
    }

    const wash = h("div", { class: "wash" });
    // A theme's wash: [inner, mid, outer, shade?, edge?] (#rrggbb); shade and edge default to mid and outer with alpha.
    // Without three valid stops the default red wash is kept; a missing or invalid shade or edge (#rrggbb[aa]) is derived instead.
    const hex6 = v => typeof v === "string" && /^#[0-9a-f]{6}$/i.test(v);
    const hexA = v => typeof v === "string" && /^#[0-9a-f]{6}([0-9a-f]{2})?$/i.test(v);
    const paintWash = th => {
      const w = Array.isArray(th.wash) && th.wash.slice(0, 3).filter(hex6).length === 3 ? th.wash : null;
      ["--wash-1", "--wash-2", "--wash-3", "--wash-4", "--wash-5"].forEach((k, i) => {
        const v = w && (i < 3 || hexA(w[i]) ? w[i] : i === 3 ? w[1] + "b0" : w[2] + "f0");
        if (v) wash.style.setProperty(k, v);
        else wash.style.removeProperty(k);
      });
    };
    const gridc = h("canvas", { class: "gridc" });
    // closed-captioning overlay (see "closed captioning" below): three roll-up caption rows in a frame scaled like the stage
    const ccRows = h("div", { class: "cc-box" }, h("div"), h("div"), h("div"));
    const ccF = h("div", { class: "cc-f" }, ccRows);
    const ccEl = h("div", { class: "cc", "aria-hidden": "true" }, ccF);
    // kiosk mode starts captioned; turning CC off keeps it off for later kiosk runs until it is turned back on
    let capOn = false,
      capPref = true;
    // voice is opt-in; once turned on it holds for later kiosk runs until it is turned off
    let voiceOn = false,
      voicePref = false;
    const stageOnly = [
      ...(accessibilityLauncher ? [accessibilityLauncher] : []),
      canvas,
      wash,
      gridc,
      stage,
      inkPad,
      ccEl,
      progress,
      dots,
      stp,
      arrows,
      vnb,
      ksb,
      ccb,
      vcb,
      ...(EMBED || PRESENTER ? [] : [pwb, tmb, toolbar]),
      shBtn,
      ...(wzBtn ? [wzBtn] : []),
      arBtn,
      bxBtn,
      zmBtn,
      clBtn,
      notesBtn,
      smBtn,
      fzBtn,
      ...(config.sound ? [snd] : []),
      notes,
      tourP
    ];
    for (const node of stageOnly) node.classList.add("cracktro-stage-only");
    document.body.append(...stageOnly);
    // Keyboard and reading order follow the rendered chrome: CSS places these fixed controls differently by width,
    // kiosk mode and the tools on show, so their DOM order is re-sorted into rows (top to bottom, then left to right)
    // at start, on resize and just before each Tab. Hidden controls keep their relative order after the visible ones.
    let dock = stageOnly.slice(stageOnly.indexOf(dots), stageOnly.indexOf(notes));
    const orderDock = () => {
      const boxes = dock.map(el => ({ el, r: el.getBoundingClientRect() }));
      const shown = boxes.filter(({ r }) => r.width && r.height).sort((a, b) => a.r.top + a.r.bottom - b.r.top - b.r.bottom);
      const rows = [];
      for (const box of shown) {
        const cy = (box.r.top + box.r.bottom) / 2,
          row = rows.at(-1);
        if (row && cy - row.cy < 17) row.items.push(box);
        else rows.push({ cy, items: [box] });
      }
      const order = [...rows.flatMap(row => row.items.sort((a, b) => a.r.left - b.r.left)), ...boxes.filter(box => !shown.includes(box))].map(box => box.el);
      if (order.every((el, i) => el === dock[i])) return;
      const focused = document.activeElement;
      // moveBefore (where supported) keeps focus and state; insertBefore drops focus, which is restored below
      const body = /** @type {any} */ (document.body);
      for (const el of order) body.moveBefore ? body.moveBefore(el, notes) : body.insertBefore(el, notes);
      dock = order;
      if (focused instanceof HTMLElement && focused !== document.activeElement && focused.isConnected) focused.focus({ preventScroll: true });
    };
    let dockFrame = 0;
    const queueOrderDock = () => {
      cancelAnimationFrame(dockFrame);
      dockFrame = requestAnimationFrame(orderDock);
    };
    // mode classes (kiosk, wizard, tools) and shown/hidden controls move the dock without a resize; reordering only
    // moves nodes, so it never triggers this attribute observer again
    const dockWatch = new MutationObserver(queueOrderDock);
    dockWatch.observe(document.body, { attributes: true, attributeFilter: ["class"] });
    for (const el of dock) dockWatch.observe(el, { attributes: true, attributeFilter: ["class", "hidden"] });
    addEventListener("keydown", e => e.key === "Tab" && !readingMode && orderDock(), true);
    // Band-header tiles have a fixed height: shrink a row's labels together, a pixel at a time down to 60%, until every
    // label fits its tile both ways (no overflow, no clamp, no word wider than the tile). Fonts and skins change the
    // metrics, so it reruns when fonts load and on a skin switch.
    const fitTiles = () => {
      for (const ol of stage.querySelectorAll(".bh-row")) {
        const ts = [...ol.querySelectorAll(".bh-t")];
        ts.forEach(t => t.style.removeProperty("font-size"));
        if (!ts.length || !ol.clientHeight) continue;
        const fits = () =>
          ts.every(t => {
            const li = t.parentElement;
            return li.scrollHeight <= li.clientHeight + 1 && t.scrollHeight <= t.clientHeight + 1 && t.scrollWidth <= t.clientWidth + 1;
          });
        const base = parseFloat(getComputedStyle(ts[0]).fontSize);
        for (let fs = base; !fits() && fs > base * 0.6;) {
          fs--;
          ts.forEach(t => (t.style.fontSize = `${fs}px`));
        }
      }
      // A band title fits its column and ends above the tile row: the title shrinks first (to 45%), then the
      // subtitle and question (to 75%), so any title, subtitle and question an author supplies stays on the slide.
      for (const head of stage.querySelectorAll(".bh-head")) {
        const h2 = head.querySelector("h2"),
          row = head.parentElement?.querySelector(".bh-row"),
          small = [...head.querySelectorAll(".bh-sub, .bh-q")];
        [h2, ...small].forEach(e => e?.style.removeProperty("font-size"));
        if (row instanceof HTMLElement) row.style.removeProperty("--bh-lift");
        if (!h2 || !row || !head.clientHeight) continue;
        const fits = () => h2.scrollWidth <= head.clientWidth + 1 && head.offsetTop + head.offsetHeight <= row.offsetTop - 24;
        const base = parseFloat(getComputedStyle(h2).fontSize);
        for (let fs = base; !fits() && fs > base * 0.45;) h2.style.fontSize = `${(fs -= 2)}px`;
        const bases = small.map(e => parseFloat(getComputedStyle(e).fontSize));
        for (let k = 1; !fits() && k > 0.75;) {
          k -= 0.05;
          small.forEach((e, i) => (e.style.fontSize = `${bases[i] * k}px`));
        }
        if (row instanceof HTMLElement && !row.classList.contains("many")) {
          const gap = row.offsetTop - head.offsetTop - head.offsetHeight;
          row.style.setProperty("--bh-lift", `${Math.min(row.classList.contains("chapters") ? 145 : 70, Math.max(0, gap - 48))}px`);
        }
      }
    };
    fitTiles();
    document.fonts?.ready.then(fitTiles);
    document.fonts?.addEventListener?.("loadingdone", fitTiles);
    // the pressed state (sound on) and the struck-out icon (.off) always follow the sound service
    const paintSound = () => {
      snd.classList.toggle("off", !!sfx.muted);
      snd.setAttribute("aria-pressed", String(!sfx.muted));
    };
    paintSound();
    // Skin switch (T, a link's skin param, controller.skin): band themes, chrome tokens, typography and sound style
    // change in place; the background eases to the new theme like a band change.
    const skt = h("div", { class: "skt cracktro-stage-only", role: "status", "aria-live": "polite" });
    document.body.append(skt);
    let sktT = 0;
    // Re-resolve every band theme after a skin or colour-scheme change; announces a new mode as cracktro:scheme.
    function restyle() {
      const was = MODE;
      buildThemes();
      paintSkin();
      for (const r of rows)
        if (r.header) {
          const c = THEME[r.group].accent;
          r.header.el.style.setProperty("--bh", c[0]);
          r.header.el.style.setProperty("--bh2", c[2]);
        }
      for (const s of slides) s.red = !!THEME[s.group].red;
      if (cur >= 0 && !redT) {
        if (slides[cur].red) paintWash(THEME[slides[cur].group]);
        wash.classList.toggle("on", !!slides[cur].red);
        paintLight(THEME[slides[cur].group]);
      }
      onRestyle();
      if (MODE !== was) dispatchEvent(new CustomEvent("cracktro:scheme", { detail: { scheme: MODE } }));
    }
    let onRestyle = () => {};
    // scheme "auto" follows the viewer's prefers-color-scheme as it changes: the newest signal wins, so a system
    // change drops the viewer's pick.
    const savePick = () => {
      if (EMBED) return;
      try {
        if (schemePick) localStorage.setItem(SCHEME_KEY, schemePick);
        else localStorage.removeItem(SCHEME_KEY);
      } catch {}
    };
    // Chromium prints under prefers-color-scheme: light, so a print keeps the scheme on screen: the deck acts only on
    // a system value it has not acted on, outside a print.
    let printing = false,
      systemLight = prefersLight.matches;
    const onSystemScheme = () => {
      if (printing || prefersLight.matches === systemLight) return;
      systemLight = prefersLight.matches;
      if (schemePick) {
        schemePick = null;
        savePick();
      }
      restyle();
    };
    if (SCHEME === "auto") {
      prefersLight.addEventListener("change", onSystemScheme);
      addEventListener("beforeprint", () => (printing = true));
      addEventListener("afterprint", () => {
        printing = false;
        onSystemScheme();
      });
    }
    // Light mode switch (slide map, controller.scheme(mode)): only scheme "auto" decks switch; a pick that matches the
    // system preference is forgotten so the deck keeps following it.
    /** @param {"dark" | "light" | null} mode */
    function setScheme(mode) {
      if (SCHEME !== "auto") return MODE;
      schemePick = mode === "dark" || mode === "light" ? ((mode === "light") === prefersLight.matches ? null : mode) : null;
      savePick();
      restyle();
      return MODE;
    }
    /** @param {CracktroDeck.ColorVision} family */
    function setColorVision(family) {
      if (family !== "off" && !Object.hasOwn(VISION, family)) throw new Error(`CracktroDeck: unknown color vision family "${family}"`);
      colorVision = family;
      if (!EMBED)
        try {
          if (family === "off") localStorage.removeItem(visionKey);
          else localStorage.setItem(visionKey, family);
        } catch {}
      restyle();
      return colorVision;
    }
    function setSkin(name, persist = true) {
      if (!skinOk(name)) return skin;
      if (persist)
        try {
          localStorage.setItem(SKIN_KEY, name);
        } catch {}
      if (name === skin) return skin;
      skin = name;
      restyle();
      fitTiles();
      document.fonts?.ready.then(fitTiles);
      const sk = SKINS[skin];
      skt.replaceChildren(sk.title || skin, ...(sk.summary ? [h("small", {}, sk.summary)] : []));
      skt.classList.add("on");
      clearTimeout(sktT);
      sktT = setTimeout(() => skt.classList.remove("on"), 1600);
      return skin;
    }
    const cycleSkin = (d = 1) => setSkin(SKIN_NAMES[(SKIN_NAMES.indexOf(skin) + d + SKIN_NAMES.length) % SKIN_NAMES.length]);
    // Animations on or off (Q, controller.motion): remembered like the skin; an embed never changes the saved pick.
    function setMotion(on, persist = !EMBED) {
      if (persist)
        try {
          localStorage.setItem(MOTION_KEY, on ? "on" : "off");
        } catch {}
      if (on === !motionOff) return on;
      setMotionOff(!on);
      skt.replaceChildren(on ? "Animations on" : "Animations off", h("small", {}, on && osReduced.matches ? "the system asks for reduced motion" : "Q toggles"));
      skt.classList.add("on");
      clearTimeout(sktT);
      sktT = setTimeout(() => skt.classList.remove("on"), 1600);
      return on;
    }

    // Dot map: the longest band of 8px dots with 5px gaps (examples are 4px with 3px gaps), plus the dock.
    const dotsWidth = 28 + Math.max(...rows.map(r => r.items.reduce((w, s) => w + (s.parent ? 7 : 13), r.header ? 13 : 0))) + 16 + 400;
    const wizardWidth = wzBtn ? 40 : 0;
    document.documentElement.style.setProperty("--wz", `${wizardWidth}px`);
    layoutToolbar = () => {
      if (PRESENTER || EMBED) return;
      // Reserve half the window for the dots and step pips, and 550px for the built-in tools including Clear and Examples.
      const toolsWidth = toolbar.querySelectorAll('button:not([data-visibility="kiosk"])').length * 40;
      const separate = toolsWidth > 0 && innerWidth / 2 < 550 + wizardWidth + toolsWidth;
      const extra = wizardWidth + (separate ? 0 : toolsWidth);
      toolbar.classList.toggle("separate", separate);
      document.documentElement.style.setProperty("--dock-extra", `${extra}px`);
      document.body.classList.toggle("compact-nav", dotsWidth > innerWidth - 430 - extra);
      queueOrderDock();
    };
    addEventListener("resize", layoutToolbar);
    layoutToolbar();
    const fit = () => {
      if (PRESENTER) return fitPresenter();
      const s = Math.min(innerWidth / W, innerHeight / H);
      fitS = s;
      fitC = [innerWidth / 2, innerHeight / 2];
      ccF.style.transform = `scale(${s}) translate(-50%, -50%)`;
      paintStage(false);
      // Captions sit 72px above the stage bottom; a letterbox below the stage (in stage px) lets them move down, off
      // the slide when it fits three rows (~176px) plus 16px, easing to 24px from the window bottom.
      const below = Math.max(0, (innerHeight / s - H) / 2);
      ccRows.style.bottom = `${Math.max(-192, 72 - below - Math.min(48, below))}px`;
    };
    addEventListener("resize", fit);
    fit();

    // Compact dock idle fade (see body.nav-idle in the runtime styles); mouse moves count only for a real mouse,
    // so a touch never relies on sticky hover to wake the controls.
    let idleT = null;
    const wake = e => {
      if (e?.type === "pointermove" && e.pointerType !== "mouse") return;
      document.body.classList.remove("nav-idle");
      clearTimeout(idleT);
      idleT = setTimeout(() => document.body.classList.add("nav-idle"), 2500);
    };
    for (const t of ["touchstart", "pointerdown", "pointermove", "keydown", "focusin"]) addEventListener(t, wake, { capture: true, passive: true });
    wake();

    // F toggles fullscreen where the browser allows it (standard or WebKit-prefixed API). iPhone Safari offers no
    // page fullscreen; there the deck draws edge to edge and runs without browser bars when added to the Home Screen.
    function toggleFullscreen() {
      /** @type {any} */
      const d = document;
      const p = d.fullscreenElement || d.webkitFullscreenElement ? (d.exitFullscreen || d.webkitExitFullscreen)?.call(d) : (d.documentElement.requestFullscreen || d.documentElement.webkitRequestFullscreen)?.call(d.documentElement);
      p?.catch?.(() => {});
    }

    // Turns the deck's sound on or off (the sound button, M, a launch link, controller.sound) and announces a change as
    // the window event cracktro:sound, so slides with audio of their own (a repository city) follow it. Returns whether
    // it is on: never in an embed, the presenter window or a deck without sound.
    function setSound(on) {
      if (config.sound && !!on === !!sfx.muted) {
        sfx.toggle();
        paintSound();
        if (sfx !== SILENT) dispatchEvent(new CustomEvent("cracktro:sound", { detail: { on: !sfx.muted } }));
      }
      return sfx !== SILENT && !sfx.muted;
    }
    function toggleSound() {
      if (!config.sound) return;
      setSound(sfx.muted);
      snd.classList.add("flash");
      setTimeout(() => snd.classList.remove("flash"), 400);
    }

    // ---------- kiosk ----------
    // Kiosk mode walks the visible main line (tour or view; column examples are skipped) in deck order, wrapping from
    // the last slide to the first. Like embed mode it plays each slide's in-slide steps (onNext) on its own: a step
    // every quarter kiosk interval (each once a timed slide's remaining() autoplay is over), then the finished slide
    // stays a full dwell before the next one. It asks for fullscreen from the K key or dock
    // button (a user gesture) and, while sound is on, unlocks audio from that same gesture so band music plays on the
    // timed moves; the sound toggle stays beside the stop button. If the browser lacks or refuses fullscreen, slides
    // still rotate in the window. Escape, K, the button or leaving fullscreen stop it; a manual move restarts the
    // countdown. One timer at a time, cleared on every re-arm and stop.
    const KIOSK_MS = Math.max(1000, Number(config.kioskInterval) || 15000),
      KIOSK_STEP_MS = Math.max(500, KIOSK_MS / 4);
    // presenter link state (see ---------- presenter ----------): while a presenter window drives this one, kiosk mode
    // holds the slide instead of rotating, and leaving fullscreen keeps it running
    let linked = false,
      pwOpening = false;
    /** @type {{ t: ReturnType<typeof setTimeout> | null, hold: number, since: number, full: boolean, entered: boolean } | null} */
    let kiosk = null;
    /** @type {any} */
    const doc = document;
    const fsEl = () => doc.fullscreenElement || doc.webkitFullscreenElement || null;
    const exitFs = () => {
      try {
        (doc.exitFullscreen || doc.webkitExitFullscreen)?.call(doc)?.catch?.(() => {});
      } catch {}
    };
    const kioskNext = () => {
      for (let k = 1; k <= slides.length; k++) {
        const i = (cur + k) % slides.length;
        if (vis(i) && !slides[i].parent) return i;
      }
      return cur;
    };
    const kioskDwell = () => (capOn ? Math.max(KIOSK_MS, capDwell(cur)) : KIOSK_MS);
    // whether the current slide still has in-slide steps to play: its steps() count when it has one, else any onNext
    const kioskStepsLeft = () => {
      const s = slides[cur];
      if (!s?.onNext) return false;
      const n = s.steps?.();
      return Array.isArray(n) ? n[0] < n[1] : true;
    };
    /** @param {number} [ms] */
    const kioskArm = ms => {
      if (!kiosk) return;
      clearTimeout(kiosk.t);
      if (linked) return;
      // a fresh countdown (new slide, manual move, toggle) restarts the voice hold and the slide's dwell clock; only
      // the timer's own re-arms keep them
      if (ms == null) {
        kiosk.hold = 0;
        kiosk.since = performance.now();
      }
      kiosk.t = setTimeout(
        () => {
          if (!kiosk) return;
          // hold the slide while any dialog (search, map, a deck's own modal) is open
          if (document.querySelector("dialog[open], [aria-modal='true']")) return kioskArm();
          const s = slides[cur];
          // play the slide's in-slide steps first, each once a timed slide's autoplay is over
          if (kioskStepsLeft()) {
            const r = s.remaining?.() || 0;
            if (r > 0) return kioskArm(r);
            settlement.invalidate();
            if (s.onNext?.call(s)) {
              sfx.step?.(1);
              kiosk.since = performance.now();
              return kioskArm(kioskStepsLeft() ? KIOSK_STEP_MS : kioskDwell());
            }
          }
          // the finished slide stays a full dwell (a slide without steps() may only learn it is done here)
          const left = kioskDwell() - (performance.now() - kiosk.since);
          if (left > 50) return kioskArm(left);
          // hold the slide while its voice is still speaking, for at most VOICE_HOLD_MS past the dwell (see "voice" below)
          if (voiceBusy()) {
            if (!kiosk.hold) {
              kiosk.hold = performance.now();
              dbgSpeech("kiosk holds slide %s for the voice (at most %d ms)", slides[cur].id, VOICE_HOLD_MS);
            }
            if (performance.now() - kiosk.hold < VOICE_HOLD_MS) return kioskArm(500);
            dbgSpeech("voice hold timed out on slide %s; advancing", slides[cur].id);
          }
          go(kioskNext());
          kioskArm();
        },
        ms ?? (kioskStepsLeft() ? KIOSK_STEP_MS : kioskDwell())
      );
    };
    const paintKiosk = () => {
      const label = kiosk ? "Stop kiosk mode" : "Start kiosk mode: rotate slides in fullscreen",
        keys = kiosk ? "K or Esc" : "K";
      ksb.setAttribute("aria-pressed", String(!!kiosk));
      ksb.setAttribute("aria-label", `${label} (${keys})`);
      ksb.setAttribute("aria-keyshortcuts", kiosk ? "K Escape" : "K");
      ksb.title = `${label} (${keys})`;
      ksb.replaceChildren(kiosk
        ? strokeIcon({}, svgElement("rect", { x: 7, y: 7, width: 10, height: 10, rx: 1.5, fill: "currentColor" }))
        : strokeIcon({}, path("M4 9V5h4M20 9V5h-4M4 15v4h4M20 15v4h-4"), path("M10 9l5 3-5 3z", { fill: "currentColor" })));
      document.body.classList.toggle("kiosk", !!kiosk);
    };
    function setKiosk(on) {
      on = !!on && !PRESENTER && !readingMode;
      if (on === !!kiosk) return on;
      if (on) {
        kiosk = { t: null, hold: 0, since: 0, full: !!fsEl(), entered: false };
        setInk(null);
        setZoom(false);
        const k = kiosk;
        if (config.sound && !sfx.muted) sfx.unlock?.();
        const de = doc.documentElement,
          req = de.requestFullscreen || de.webkitRequestFullscreen;
        if (!k.full && req) {
          k.entered = true;
          try {
            // each session owns its request: one that lands after its session stopped (and no newer one runs) is undone
            req.call(de)?.then?.(
              () => kiosk || exitFs(),
              () => (k.entered = false)
            );
          } catch {
            k.entered = false;
          }
        }
        kioskArm();
        if (capPref) setCap(true);
        if (voicePref) setVoice(true);
      } else {
        const k = kiosk;
        clearTimeout(k.t);
        kiosk = null;
        if (capOn) setCap(false);
        if (voiceOn) setVoice(false);
        // leave the fullscreen kiosk mode asked for, not one the presenter already had
        if (k.entered && fsEl()) exitFs();
      }
      paintKiosk();
      return on;
    }
    const onFullscreen = () => {
      if (!kiosk) return;
      if (fsEl()) kiosk.full = true;
      // with a presenter window linked (or opening: some browsers leave fullscreen for a popup), the audience window
      // may leave fullscreen to move to a projector; K or the stop button still ends kiosk mode
      else if (kiosk.full && (linked || pwOpening)) kiosk.full = false;
      else if (kiosk.full) setKiosk(false);
    };
    for (const t of ["fullscreenchange", "webkitfullscreenchange"]) document.addEventListener(t, onFullscreen);
    paintKiosk();

    // ---------- tours ----------
    // A tour is a filtered view of the deck: only its slides are walked, dotted and counted; jumping to any other slide
    // (search, map, slide number, band header) leaves it but keeps a return point: the tour and its slide, parked as it
    // was. B, the pill or reaching that slide again resumes from exactly that point; X, starting a view or resuming forgets it.
    // Further jumps outside keep the first return point. config.tours holds named tours { title, bands?, slides? } (group and slide ids);
    // a view designed in the slide map travels as base64url JSON { t: title, b: bands, s: slide ids }.
    // Hash: #<slide-id>, #<slide-id>&tour=<name> or #<slide-id>&view=<payload>.
    const b64e = o =>
      btoa(String.fromCharCode(...new TextEncoder().encode(JSON.stringify(o))))
        .replace(/\+/g, "-")
        .replace(/\//g, "_")
        .replace(/=+$/, "");
    const b64d = p => JSON.parse(new TextDecoder().decode(Uint8Array.from(atob(p.replace(/-/g, "+").replace(/_/g, "/")), c => c.charCodeAt(0))));
    // An example (a slide hung `under` a pattern) rides with its pattern: without the pattern it drops out of the view.
    const resolveView = spec => {
      const bs = new Set(spec?.bands || spec?.b || []),
        ids = new Set(spec?.slides || spec?.s || []),
        set = new Set();
      slides.forEach((s, i) => (bs.has(s.group) || ids.has(s.id)) && set.add(i));
      for (const i of set) if (slides[i].parent && !set.has(slides.indexOf(slides[i].parent))) set.delete(i);
      return set.size ? set : null;
    };
    // a renamed slide id or band, or an example listed without its pattern, silently shrinks a tour: name it
    for (const [name, t] of Object.entries(TOURS)) {
      const miss = [...(t.bands || []).filter(g => !slides.some(s => s.group === g)), ...(t.slides || []).filter(id => !slides.some(s => s.id === id))];
      if (miss.length) console.warn(`CracktroDeck: tour "${name}" names unknown bands or slide ids: ${miss.join(", ")}`);
      const set = resolveView(t) || new Set(),
        orphans = (t.slides || []).filter(id => slides.some((s, i) => s.id === id && s.parent && !set.has(i)));
      if (orphans.length) console.warn(`CracktroDeck: tour "${name}" lists examples without their pattern slide: ${orphans.join(", ")}`);
      if (t.engine !== undefined && !tourEngineOf(name)) console.warn(`CracktroDeck: tour "${name}" engine ${JSON.stringify(t.engine)} is not one of ${AW_ENGINES.join(", ")}; its engines are not fixed`);
      if (requiredTours.has(name) && !set.size) throw new Error(`CracktroDeck: slide lock requires empty tour "${name}"`);
    }
    const viewFrom = q => {
      if (q.tour && Object.hasOwn(TOURS, q.tour)) {
        const set = resolveView(TOURS[q.tour]);
        return set && { key: `tour=${q.tour}`, tour: q.tour, title: TOURS[q.tour].title || q.tour, set };
      }
      if (q.view)
        try {
          const spec = b64d(q.view),
            set = resolveView(spec);
          return set && { key: `view=${q.view}`, title: typeof spec.t === "string" && spec.t.trim() ? spec.t.trim().slice(0, 80) : "Custom view", set };
        } catch {}
      return null;
    };
    /** @type {{ key: string, tour?: string, title: string, set: Set<number>, order: number[] } | null} */
    let view = null;
    // set once setView starts a reload to change the tour's fixed engine: nothing navigates until the page unloads
    let rebuilding = false;
    // Where a jump left the tour: its slide is parked as it was (no enter on return, no tick while away, its clock
    // stopped at the jump), so B resumes the exact step it showed, timed steps included.
    /** @type {{ view: NonNullable<typeof view>, n: number, at: number, off: number } | null} */
    let ret = null;
    /** @type {typeof ret} */
    let resumed = null; // the parked slide to show again without enter
    // the left slide is still on screen while its exit transition runs: frozen, no tick and no steps
    const parked = () => !!ret && ret.n === cur;
    function resumeTour() {
      const r = ret;
      if (!r || redT) return;
      setView(r.view);
      if (r.n === cur) clockOff = r.off + performance.now() - r.at;
      else {
        resumed = r;
        go(r.n);
      }
    }
    const vis = i => !view || view.set.has(i);
    const firstVis = () => slides.findIndex((s, i) => vis(i));
    const lastVis = () => {
      for (let i = slides.length - 1; i >= 0; i--) if (vis(i)) return i;
      return -1;
    };
    // an embed keeps its skin in the hash so a reload shows the same look without touching the viewer's saved pick
    const hashFor = n => `#${slides[n].id}${view ? "&" + view.key : ""}${EMBED ? `${skin ? `&skin=${encodeURIComponent(skin)}` : ""}&embed=1` : ""}${PRESENTER ? `&presenter=${encodeURIComponent(PRESENTER_SID)}` : ""}`;

    // ---------- flow-node panels ----------
    // A flow node drawn with `tooltip` or `evidence` (aw.agent/person/box) is a button: a click, Enter or Space opens the
    // Show evidence panel for it (a tooltip shows its title and explanation, evidence its excerpt) with the deck's UI
    // blip, and the node stays lit (.awi-on) until the panel closes; the panel then returns focus to it (see evidence).
    /** @param {Element} node */
    function awiShow(node) {
      const tip = AW_TOOLTIP.get(node.getAttribute("data-aw-tooltip") || "");
      if (!tip || evdOpen()) return;
      evidenceShow?.(tip.ev || tip, node);
      if (evdOpen()) sfx.ui?.("on");
    }
    stage.addEventListener("click", e => {
      const node = e.target instanceof Element ? e.target.closest("[data-aw-tooltip]") : null;
      if (node && stage.contains(node)) awiShow(node);
    });
    // Enter on a focused node opens it on keydown, Space on keyup like a native button (so the keyup cannot click the
    // panel's Close); both are taken before the deck reads them as "next"
    /** @type {Element | null} */
    let awiSpace = null;
    const awiKey = e => (e.target instanceof Element ? e.target.closest("[data-aw-tooltip]") : null);
    addEventListener(
      "keydown",
      e => {
        const node = awiKey(e);
        if (!node || !stage.contains(node) || (e.key !== "Enter" && e.key !== " ") || e.altKey || e.ctrlKey || e.metaKey) return;
        e.preventDefault();
        e.stopImmediatePropagation();
        if (e.repeat) return;
        if (e.key === "Enter") awiShow(node);
        else awiSpace = node;
      },
      true
    );
    addEventListener(
      "keyup",
      e => {
        if (e.key !== " " || !awiSpace) return;
        const node = awiSpace;
        awiSpace = null;
        e.preventDefault();
        e.stopImmediatePropagation();
        if (awiKey(e) === node) awiShow(node);
      },
      true
    );

    // ---------- navigation ----------
    let cur = -1,
      redT = null,
      readingMode = false,
      readingPaused = 0,
      readingNeedsEnter = false,
      pdfBusy = false, // a PDF export is stepping through slides (see share): the background snaps, peers stay put
      restoring = false, // a capture or recording is putting the presenter's slide back: cracktro:slide is live again
      /** @type {{ stop: boolean, wake?: () => void } | null} */
      vidRun = null, // a video recording is playing the slides (see share): peers stay put
      /** @type {{ file: File, url: string } | null} */
      vidOut = null, // the last recording, kept until it is saved, replaced or discarded (see share)
      pdfStill = false, // the export holds the current slide's still() frame: no tick
      bgN = null, // slide whose THEME the background shows while a staged light/dark swap is pending
      navN = 0; // moves started; a click that navigates already gets the slide whoosh, so no button tick
    const timedPending = () => {
      const remaining = slides[cur]?.remaining?.() ?? 0;
      return Number.isFinite(remaining) && remaining > 0;
    };
    // Infinite CSS and Web Animations in the current slide play MAX_LOOPS iterations per visit, then hold their last
    // frame. loopCaps remembers the capped ones per slide so entering it again restarts their count; settling and
    // exports ignore them like the infinite loops they replace.
    /** @type {WeakSet<Animation>} */
    const loopCapped = new WeakSet();
    /** @type {WeakMap<Element, Set<Animation>>} */
    const loopCaps = new WeakMap();
    let loopSweep = -Infinity;
    const capLoops = (/** @type {Element} */ el, /** @type {number} */ t) => {
      if (MAX_LOOPS === Infinity || t - loopSweep < 400) return;
      loopSweep = t;
      for (const a of el.getAnimations?.({ subtree: true }) || []) {
        const fx = a.effect;
        if (loopCapped.has(a) || !fx || fx.getTiming().iterations !== Infinity) continue;
        const { fill } = fx.getTiming();
        fx.updateTiming({ iterations: MAX_LOOPS, fill: fill === "backwards" ? "both" : fill === "none" || fill === "auto" ? "forwards" : fill });
        loopCapped.add(a);
        let set = loopCaps.get(el);
        if (!set) loopCaps.set(el, (set = new Set()));
        set.add(a);
      }
    };
    const restartLoops = (/** @type {Element} */ el) => {
      const set = loopCaps.get(el);
      if (set) for (const a of set) a.playState === "idle" ? set.delete(a) : (a.currentTime = 0);
    };
    const settlement = createSettler(
      () => ({ index: cur, id: slides[cur]?.id || "", steps: slideSteps() }),
      () => cur < 0 || !!document.getElementById("cracktro-loader") || document.fonts?.status === "loading" ||
        (!readingMode && (!!redT || timedPending() ||
          [...(slides[cur]?.el.querySelectorAll("img") || [])].some(img => !img.complete) ||
          [slides[cur]?.el, wash, progress, dots, stp].some(el => (el?.getAnimations?.({ subtree: true }) || []).some(a => !loopCapped.has(a) &&
            (a.pending || a.playState === "running") && Number.isFinite(a.effect?.getComputedTiming().endTime))))),
      state => dispatchEvent(new CustomEvent("cracktro:settled", { detail: state }))
    );
    // entering a "red" slide forward: the current slide first fades to red, then the red slide enters under the wash
    function go(n, { restart = false } = {}) {
      n = Math.max(0, Math.min(slides.length - 1, n));
      if (redT || rebuilding) return;
      if (restart && ret?.n === n) { ret = null; resumed = null; paintTourP(); }
      // coming back to the slide a jump left, by any route, resumes the tour there
      if (!restart && ret && !view && n === ret.n) return (navN++, resumeTour());
      if (!vis(n)) {
        // jumping outside the tour leaves it, parking its slide (a jump from outside keeps the first return point)
        if (view && cur >= 0 && vis(cur)) ret = { view, n: cur, at: performance.now(), off: clockOff };
        setView(null, true);
      }
      if (n === cur && !restart) return trackSlideProgress(n);
      dbgNav("go %d from %d%s", n, cur, restart ? " (restart)" : "");
      settlement.invalidate();
      navN++;
      if (cur >= 0 && n > cur && slides[n].red && !slides[cur].red && !readingMode && !reducedMotion()) {
        paintWash(THEME[slides[n].group]);
        wash.classList.add("on", "cover");
        redT = setTimeout(() => {
          redT = null;
          show(n, true, restart ? 1 : undefined);
        }, 900);
        return;
      }
      // light <-> dark band: stage it so nothing overlaps; old slide fades out, then the background swaps, then the new slide enters
      if (cur >= 0 && !!THEME[slides[n].group].light !== !!THEME[slides[cur].group].light && !readingMode && !reducedMotion()) {
        const old = slides[cur].el;
        old.classList.add("fadeout");
        wash.style.transitionDuration = ".6s";
        wash.classList.remove("on");
        redT = setTimeout(() => {
          bgN = n;
          paintLight(THEME[slides[n].group]);
          redT = setTimeout(() => {
            redT = null;
            show(n, true, restart ? 1 : undefined);
          }, 900);
        }, 600);
        return;
      }
      show(n, false, restart ? 1 : undefined);
    }
    const liveSlide = createLiveSlide(LIVE_TOKEN);
    /** @param {number} n @param {boolean} exporting */
    function refreshLiveSlide(n, exporting) {
      const binding = slides[n]?.liveData;
      if (LIVE_TOKEN && binding && !exporting && !EMBED && !PRESENTER && !readingMode && !locks.has(slides[n]) &&
          document.querySelector('meta[name="cracktro-live-data"][content="enabled"]')) {
        void liveSlide.start(binding);
      }
    }
    // siblings in a group push left (right going back); crossing into another group slides up (down going back)
    function show(n, covered, direction) {
      const dir = direction ?? (cur >= 0 && n < cur ? -1 : 1);
      const prev = cur;
      liveSlide.stop();
      // the slide being left stops its own work (timers, simulators) before the next one enters
      if (prev >= 0) {
        try {
          slides[prev].leave?.(dir);
        } catch (e) {
          console.error(e);
        }
      }
      if (slides[n].red) paintWash(THEME[slides[n].group]);
      wash.classList.toggle("on", !!slides[n].red);
      if (!readingMode) {
        sfx.cut();
        sfx.techno(slides[n].techno || 0);
      }
      const th = THEME[slides[n].group];
      paintLight(th);
      if (cur >= 0 && !readingMode) sfx.slide(dir, th.music, th.prog[slides[n].step % th.prog.length]);
      const vert = cur >= 0 && slides[n].group !== slides[cur].group ? (dir > 0 ? "up" : "down") : cur >= 0 && colOf(slides[n]) && colOf(slides[n]) === colOf(slides[cur]) ? (dir > 0 ? "up" : "down") : null;
      const TR = ["up-in", "up-out", "down-in", "down-out"];
      if (cur >= 0 && covered) {
        // already hidden under the red wash: drop it instantly so it doesn't flash back when the wash moves behind the stage
        const old = slides[cur].el;
        clearTimeout(old._lt);
        old.classList.remove("active", "leaving", "fadeout", ...TR);
      } else if (cur >= 0) {
        const old = slides[cur].el;
        old.classList.remove("active", ...TR);
        old.style.setProperty("--dx", dir > 0 ? "100%" : "-100%");
        old.classList.add("leaving");
        if (vert) old.classList.add(vert + "-out");
        clearTimeout(old._lt);
        old._lt = setTimeout(() => old.classList.remove("leaving", ...TR), 800);
      }
      const el = slides[n].el;
      clearTimeout(el._lt);
      el.classList.remove(...TR);
      if (vert) el.classList.add(vert + "-in");
      wash.classList.remove("cover");
      wash.style.transitionDuration = "";
      bgN = null;
      el.style.setProperty("--dx", cur < 0 ? "0%" : dir > 0 ? "100%" : "-100%");
      el.classList.remove("leaving");
      void el.offsetWidth; // restart CSS animations on re-entry
      el.classList.add("active");
      cur = n;
      if (n !== goalKeep) goal = Math.max(0, posOf(n));
      goalKeep = -1;
      const r = resumed?.n === n ? resumed : null;
      resumed = null;
      if (readingMode) readingNeedsEnter = true;
      else if (r) clockOff = r.off + performance.now() - r.at;
      else {
        clockOff = 0;
        restartLoops(el);
        slides[n].enter?.(dir);
      }
      chrome(n);
      if (capOn) capEnter();
      if (voiceOn) voiceEnter();
      kioskArm();
      syncShow(n);
      // exporting: a PDF, capture or video is stepping through slides, which listeners such as the live room ignore
      const exporting = !restoring && Boolean(pdfBusy || capBusy || vidRun);
      refreshLiveSlide(n, exporting);
      window.dispatchEvent(new CustomEvent("cracktro:slide", { detail: { index: n, id: slides[n].id || "", previous: prev, previousId: prev >= 0 ? slides[prev].id || "" : "", total: slides.length, exporting } }));
      if (cur === n) trackSlideProgress(n);
    }
    function trackSlideProgress(n) {
      if (!EMBED && !PRESENTER && !pdfBusy && !capBusy && !vidRun && !rebuilding && !locks.has(slides[n])) learner.visit(slides[n].id);
      if (!locks.size || EMBED || PRESENTER || pdfBusy || capBusy || vidRun || rebuilding) return;
      const name = view?.tour;
      const slide = slides[n], rule = locks.get(slide);
      let changed = !rule && requiredSlides.has(slide.id) && recordProgress("slide", slide.id);
      if (view?.set.has(n) && requiredTours.has(name) && !tourCompleted(name)) {
        const visited = visitedTours.get(name) || new Set();
        visitedTours.set(name, visited);
        visited.add(n);
        if (visited.size === view.set.size) changed = recordProgress("tour", name) || changed;
      }
      // Rebuild the stage and all its indexes together, as for a tour that switches engines.
      if ((rule && eligible(rule)) || (changed && [...locks.values()].some(eligible))) {
        rebuilding = true;
        location.reload();
      } else if (rule) {
        paintLock(slide.el, rule);
        if (readingMode) paintLock(readBlocks, rule);
      }
    }
    function paintLock(root, rule) {
      const button = root.querySelector(".cr-lock-action");
      const status = root.querySelector(".cr-lock-status");
      const completed = rule.tour && tourCompleted(rule.tour);
      const failed = rule.tour && failedProgress.has(lockStorageKey("tour", rule.tour)) ||
        rule.afterSlides.some(id => failedProgress.has(lockStorageKey("slide", id)));
      const progress = root.querySelector(".cr-lock-progress");
      if (progress) {
        const remaining = rule.afterSlides.filter(id => !hasProgress("slide", id))
          .map(id => slides.findIndex(s => s.id === id) + 1);
        progress.textContent = remaining.length ? `Visit these slides first: ${remaining.join(", ")}.` : "Required slides visited.";
      }
      if (button) button.hidden = completed || view?.tour === rule.tour || failed;
      status.textContent = failed ? "This browser could not save progress. Allow site storage and try again." :
        completed ? "Tour complete." : view?.tour === rule.tour && rule.tour ? "Continue to the remaining tour stops." : "";
    }
    // progress, dots, dock buttons, notes and hash for slide n (also refreshed when a tour starts or ends)
    function chrome(n) {
      const at = view ? view.order.indexOf(n) : n,
        len = view ? view.order.length : slides.length;
      progress.style.transform = `scaleX(${(at + 1) / len})`;
      dotBtns.forEach((d, i) => d.classList.toggle("on", i === n));
      [...dots.children].forEach((r, i) => r.classList.toggle("on", i === slides[n].band));
      prevBtn.disabled = prevTop(n) == null;
      nextBtn.disabled = nextTop(n) == null;
      bandPrevBtn.disabled = bandTo(slides[n].band, -1) == null;
      bandNextBtn.disabled = bandTo(slides[n].band, 1) == null;
      lineStartBtn.disabled = n === mainLine(slides[n].band)[0];
      paintColumn(n);
      paintInk();
      const rule = locks.get(slides[n]);
      if (rule) paintLock(slides[n].el, rule);
      renderNotes(slides[n].notes || "", notes, n);
      if (citations(n).some(c => c.display)) paintCitations(n, slideSteps()?.[0] || 0);
      if (isBibliography(n)) {
        const host = slides[n].el.querySelector("[data-bibliography-index]");
        if (host) host.replaceChildren(bibliographyIndex({ copy: false }));
        slides[n].el.querySelector("[data-bibliography-downloads]")?.replaceChildren(...bibliographyDownloads());
      }
      notes.scrollTop = 0;
      paintPresenter(n);
      if (view) tourN.textContent = `${at + 1}/${len}`;
      if (readingMode) paintReader(n);
      history.replaceState(null, "", hashFor(n));
    }
    // Left/right walk the main line of slides (column heads, never their examples) and wrap across bands;
    // up/down walk a column, and past its ends (or off any column) move to the band above (keeping the horizontal position)
    // or to the first slide of the band below.
    // In a tour only its slides count (an example is only ever in a tour together with its pattern).
    const pat = n => (slides[n].parent ? slides.indexOf(slides[n].parent) : -1);
    const onMain = i => vis(i) && pat(i) < 0;
    const top = n => (pat(n) >= 0 ? pat(n) : n);
    const nextTop = n => {
      for (let i = top(n) + 1; i < slides.length; i++) if (onMain(i)) return i;
      return null;
    };
    const prevTop = n => {
      for (let i = top(n) - 1; i >= 0; i--) if (onMain(i)) return i;
      return null;
    };
    // first visible slide of the nearest band above (d=-1) or below (d=1) that has one
    const bandTo = (from, d) => {
      for (let b = from + d; b >= 0 && b < rows.length; b += d) {
        const i = slides.findIndex((s, k) => s.band === b && vis(k));
        if (i >= 0) return i;
      }
      return null;
    };
    // the visible main line of band b (header first, then column heads and plain slides, never examples)
    const mainLine = b => slides.reduce((a, s, i) => (s.band === b && onMain(i) && a.push(i), a), []);
    const posOf = n => mainLine(slides[n].band).indexOf(top(n));
    // Down always lands on the first slide of the band below. Up works like a text cursor: `goal` is the main-line
    // position of the last slide reached any other way, and moving up lands on that position, clamped to the band's length.
    let goal = 0,
      goalKeep = -1;
    const band = d => {
      const i = bandTo(slides[cur].band, d);
      if (i == null) return;
      const line = mainLine(slides[i].band),
        to = line.length ? line[d > 0 ? 0 : Math.min(goal, line.length - 1)] : i;
      goalKeep = to;
      go(to);
    };
    const lineStart = () => {
      const line = mainLine(slides[cur].band);
      if (line.length) go(line[0]);
    };
    // the visible part of a slide's column, pattern first, or null when there is nothing to walk
    const colList = s => {
      const col = colOf(s);
      if (!col || !vis(slides.indexOf(col))) return null;
      const list = [col, ...col.kids.filter(k => vis(slides.indexOf(k)))];
      return list.length > 1 ? list : null;
    };
    // A key press that would leave the band (↓ past a column's last example, → past a band's last slide, ← before its
    // first) first wiggles the visible dock button for that move and stays put; the next press goes. A held key never
    // goes, so auto-repeat cannot skip the warning. Without a visible button the move happens at once.
    let nudgedAt = -1,
      nudgedKey = "";
    const nudgeBtns = [vnb, prevBtn, nextBtn];
    const nudge = (btn, key, held) => {
      if ((!held && nudgedAt === cur && nudgedKey === key) || !btn.getClientRects().length) return false;
      nudgedAt = cur;
      nudgedKey = key;
      btn.classList.remove("wiggle");
      void btn.offsetWidth;
      btn.classList.add("wiggle");
      return true;
    };
    for (const b of nudgeBtns) b.addEventListener("animationend", e => e.animationName === "vwiggle" && b.classList.remove("wiggle"));
    const vstep = (d, held) => {
      const list = colList(slides[cur]);
      if (!list) return band(d);
      const i = list.indexOf(slides[cur]) + d;
      if (i >= 0 && i < list.length) go(slides.indexOf(list[i]));
      else if (!(d > 0 && nudge(vnb, "down", held))) band(d);
    };
    function paintColumn(n) {
      if (n !== nudgedAt) nudgedAt = -1;
      for (const b of nudgeBtns) b.classList.remove("wiggle");
      const list = colList(slides[n]);
      vnb.classList.toggle("on", !!list);
      if (!list) return (vnb._nav = null);
      const col = list[0],
        N = list.length - 1,
        at = list.indexOf(slides[n]),
        back = at === N,
        label = at ? (back ? "Back to the pattern" : `Next example (${at + 1} of ${N})`) : `${N} example${N > 1 ? "s" : ""} below`;
      vnb.classList.toggle("head", at === 0);
      vnb.setAttribute("aria-label", label);
      vnb.setAttribute("aria-keyshortcuts", back ? "U" : "ArrowDown");
      vnb.title = `${label} (${back ? "U" : "↓"})`;
      vnb.replaceChildren(strokeIcon({ "stroke-width": 2.5 }, path(back ? "M12 19V5M5 12l7-7 7 7" : "M12 5v14M5 12l7 7 7-7")), h("span", { class: "vnb-t" }, at ? `${at}/${N}` : N));
      vnb._nav = back ? () => go(slides.indexOf(col)) : () => vstep(1);
    }
    // Cmd/Alt+Left/Right, the dock arrows and swipes always change slide; Right/Space/Enter and Left/Backspace
    // run the slide's in-slide steps (onNext/onPrev) first and change slide only when none is left.
    const next = () => {
        const i = nextTop(cur);
        if (i != null) go(i);
      },
      prev = () => {
        const i = prevTop(cur);
        if (i != null) go(i);
      },
      // a consumed step is mirrored to a linked presenter or audience window (see ---------- presenter ----------)
      stepNext = held => stepSlide(1, held),
      stepPrev = held => stepSlide(-1, held);
    function stepSlide(direction, held, stayOnSlide = false) {
      if (parked() || redT) return false;
      settlement.invalidate();
      const before = stepCapture();
      if ((direction > 0 ? slides[cur].onNext : slides[cur].onPrev)?.call(slides[cur])) {
        stepAnnounce(direction, before);
        sfx.touch();
        sfx.step(direction);
        post({ t: "step", d: direction, n: cur });
        return true;
      }
      if (stayOnSlide) return false;
      // Keyboard presses (held when auto-repeating) nudge before leaving the band.
      const keyed = held !== undefined;
      const to = direction > 0 ? nextTop(cur) : prevTop(cur);
      if (keyed && to != null && slides[to].band !== slides[cur].band && nudge(direction > 0 ? nextBtn : prevBtn, direction > 0 ? "next" : "prev", held)) return false;
      (direction > 0 ? next : prev)();
      return false;
    }

    let jumpBuf = "",
      jumpT = null;
    addEventListener("keydown", e => {
      if (EMBED || readingMode) return; // the reading view uses native keyboard scrolling and controls
      /** @type {any} */
      const target = e.target;
      if (lobby) {
        // the kiosk lobby waits for its Start button (Enter or Space on it); Escape browses the deck instead
        if (e.key === "Escape") {
          e.preventDefault();
          closeLobby();
        }
        return;
      }
      if (tmr.open) {
        // the modal timer owns the keys, even if focus fell outside it (Escape included)
        if (!tmr.contains(target)) e.key === "Escape" ? tmrClose() : tmrKey(e);
        return;
      }
      if (fz.open || smp.open || accessibility.open || shr.open || wizOpen() || evdOpen() || target.closest?.("dialog:modal")) return; // dialogs handle their own keys
      if (target.closest?.(".cr-notes") && !["n", "N", "Escape"].includes(e.key)) return;
      if (target.closest?.(".cr-bib-index input, .cr-bib-copy textarea") || (target.closest?.(".cr-bib-index") && ["PageDown", "PageUp", "Home", "End", "ArrowUp", "ArrowDown", " "].includes(e.key))) return;
      if (inkKey(e)) {
        e.preventDefault();
        return;
      }
      // Ctrl+3 opens the break timer, as in ZoomIt
      if (e.ctrlKey && !e.altKey && !e.metaKey && (e.code === "Digit3" || e.key === "3")) {
        e.preventDefault();
        openTimer();
        return;
      }
      if ((e.metaKey || e.ctrlKey) && !e.altKey && (e.key === "k" || e.key === "K")) {
        e.preventDefault();
        openSearch();
        return;
      }
      // Cmd+Left/Right (macOS) or Alt+Left/Right (Windows, Linux) change slide; preventDefault stops browser history moves
      if (e.metaKey !== e.altKey && !e.ctrlKey && !e.shiftKey && (e.key === "ArrowRight" || e.key === "ArrowLeft")) {
        if (target.closest?.("input, textarea, select, [contenteditable]")) return;
        e.preventDefault();
        (e.key === "ArrowRight" ? next : prev)();
        return;
      }
      if (e.metaKey || e.ctrlKey || e.altKey) return;
      if (e.key === "/" && !target.closest?.("input, textarea, select, [contenteditable]")) {
        e.preventDefault();
        openSearch();
        return;
      }
      if ((e.key === "Enter" || e.key === " ") && target.closest?.("a, button, input, textarea, select, [contenteditable]")) return;
      if (!parked() && slides[cur].onKey?.(e)) {
        sfx.touch();
        e.preventDefault();
        post({ t: "key", n: cur, key: e.key, code: e.code, shiftKey: e.shiftKey });
        return;
      }
      // typing a slide number then Enter jumps there (the dots' shortcut); the digits expire after 2 s
      const typed = jumpBuf;
      jumpBuf = "";
      clearTimeout(jumpT);
      if (/^[0-9]$/.test(e.key)) {
        jumpBuf = (typed + e.key).slice(-4);
        jumpT = setTimeout(() => (jumpBuf = ""), 2000);
        return;
      }
      if (e.key === "Enter" && +typed) {
        e.preventDefault();
        go(+typed - 1);
        return;
      }
      if (e.key === " " || e.key === "Enter" || e.key === "ArrowRight") {
        e.preventDefault();
        stepNext(e.repeat);
      } else if (e.key === "Backspace" || e.key === "ArrowLeft") {
        e.preventDefault();
        stepPrev(e.repeat);
      } else if (e.key === "PageDown" || e.key === "PageUp") {
        e.preventDefault();
        band(e.key === "PageDown" ? 1 : -1);
      } else if (e.key === "ArrowDown" || e.key === "ArrowUp") {
        e.preventDefault();
        e.shiftKey ? band(e.key === "ArrowDown" ? 1 : -1) : vstep(e.key === "ArrowDown" ? 1 : -1, e.repeat);
      } else if (e.key === "u" || e.key === "U") {
        const col = colOf(slides[cur]);
        if (col) go(slides.indexOf(col));
      } else if (e.key === "Home" && e.shiftKey) lineStart();
      else if (e.key === "Home") go(firstVis());
      else if (e.key === "End") go(lastVis());
      else if (e.key === "f" || e.key === "F") toggleFullscreen();
      else if ((e.key === "k" || e.key === "K") && !e.repeat && !PRESENTER && !target.closest?.("input, textarea, select, [contenteditable]")) setKiosk(!kiosk);
      else if ((e.key === "c" || e.key === "C") && !e.repeat && !PRESENTER && !target.closest?.("input, textarea, select, [contenteditable]")) toggleCap();
      else if ((e.key === "v" || e.key === "V") && !e.repeat && !PRESENTER && !target.closest?.("input, textarea, select, [contenteditable]")) toggleVoice();
      else if ((e.key === "p" || e.key === "P") && kiosk && !e.repeat && !target.closest?.("input, textarea, select, [contenteditable]")) openPresenter();
      else if ((e.key === "h" || e.key === "H") && PRESENTER && !e.repeat && !target.closest?.("input, textarea, select, [contenteditable]")) (e.shiftKey ? pvReset : pvPause).click();
      else if (e.key === "Escape" && kiosk && !e.defaultPrevented) {
        e.preventDefault();
        setKiosk(false);
      } else if (e.key === "n" || e.key === "N") toggleNotes();
      else if (e.key === "Escape" && notes.classList.contains("on")) toggleNotes();
      else if (e.key === "m" || e.key === "M") toggleSound();
      else if (e.key === "g" || e.key === "G") openMap();
      else if ((e.key === "w" || e.key === "W") && wizard && !e.repeat && !target.closest?.("input, textarea, select, [contenteditable]")) {
        e.preventDefault();
        openWizard();
      } else if ((e.key === "x" || e.key === "X") && (view || ret)) setView(null);
      else if ((e.key === "b" || e.key === "B") && ret && !e.repeat && !target.closest?.("input, textarea, select, [contenteditable]")) {
        e.preventDefault();
        resumeTour();
      } else if ((e.key === "s" || e.key === "S") && !e.repeat && !target.closest?.("input, textarea, select, [contenteditable]")) {
        e.preventDefault();
        openShare();
      } else if ((e.key === "t" || e.key === "T") && SKIN_NAMES.length > 1 && !e.repeat && !target.closest?.("input, textarea, select, [contenteditable]")) {
        e.preventDefault();
        cycleSkin(e.shiftKey ? -1 : 1);
      } else if ((e.key === "q" || e.key === "Q") && !e.repeat && !target.closest?.("input, textarea, select, [contenteditable]")) {
        e.preventDefault();
        setMotion(motionOff);
      } else if (e.key === "Escape" && !e.defaultPrevented && /** @type {any} */ (document.activeElement)?.blur && document.activeElement !== document.body) {
        // Escape that nothing else used releases focus (a graph, a control, a field), handing keys back to the deck;
        // the next Tab continues from where focus was
        e.preventDefault();
        /** @type {any} */ (document.activeElement).blur();
      }
    });
    // Button feedback: a real click on a control plays sfx.ui (subtle; "on"/"off" for a toggle's new state) once its
    // handlers have run, unless the click already made a sound (a move's whoosh, a step, the mute toggle, a slide cue).
    const UI_SEL = 'button, summary, input[type="checkbox"], input[type="radio"], [role="button"], [role="switch"], [role="tab"], [role^="menuitem"], [role="option"]';
    addEventListener(
      "click",
      e => {
        if (!e.isTrusted || readingMode || typeof sfx.ui !== "function") return;
        const el = e.target instanceof Element ? e.target.closest(UI_SEL) : null;
        if (!el || el.matches(':disabled, [aria-disabled="true"]') || el.closest("#cracktro-a11y, [aria-controls='cracktro-a11y']")) return;
        const heard = sfx.played,
          moved = navN;
        setTimeout(() => {
          if (sfx.played !== heard || navN !== moved) return;
          const on = el instanceof HTMLInputElement ? String(el.checked) : (el.getAttribute("aria-pressed") ?? el.getAttribute("aria-checked"));
          sfx.ui(on === "true" ? "on" : on === "false" ? "off" : "press");
        });
      },
      true
    );
    // Clicks never move between slides (only keys, the dock, swipes and jump targets do); a click on a
    // jump target (band-header tile) opens its slide. The listener sits on the stage so iOS Safari dispatches it.
    stage.addEventListener("click", e => {
      /** @type {any} */
      const tile = e.target.closest?.("[data-go]");
      if (tile && !fz.open && !smp.open && !shr.open && !lobby) go(+tile.dataset.go);
    });
    // Touch: a horizontal swipe steps along the main line, a vertical one walks the column or switches bands, and a
    // tap on a jump target opens it on touchend (cancelling the synthetic click), so taps work even when the browser
    // withholds the click. A two-finger pinch in opens the map at normal page scale.
    let tx = null,
      ty = null,
      pinch0 = null,
      ownsPinch = false;
    const touchIgnored = t => EMBED || readingMode || fz.open || smp.open || accessibility.open || shr.open || lobby || wizOpen() || !!t.closest?.(".cr-notes, .cr-bib-index, .cr-cite, dialog, input, textarea, select, [contenteditable]");
    const pageZoomed = () => (window.visualViewport?.scale ?? 1) > 1.01;
    const spread = ts => Math.hypot(ts[0].clientX - ts[1].clientX, ts[0].clientY - ts[1].clientY);
    const webkitGestures = "GestureEvent" in window;
    const cancelGesture = e => {
      if (ownsPinch && e.cancelable) e.preventDefault();
    };
    addEventListener(
      "touchstart",
      e => {
        tx = ty = pinch0 = null;
        if (ownsPinch) cancelGesture(e);
        if (touchIgnored(e.target)) return;
        if (e.touches.length === 2 && !pageZoomed() && !Array.from(e.touches).some(t => touchIgnored(t.target))) {
          pinch0 = spread(e.touches);
          // Claim the sequence on the second finger, before Safari can start its tab overview gesture.
          ownsPinch = webkitGestures;
          cancelGesture(e);
        }
        if (e.touches.length !== 1) return;
        tx = e.touches[0].clientX;
        ty = e.touches[0].clientY;
      },
      { passive: !webkitGestures }
    );
    addEventListener(
      "touchmove",
      e => {
        cancelGesture(e);
        if (e.touches.length > 1) tx = ty = null;
        if (pinch0 == null || e.touches.length !== 2 || pageZoomed() || touchIgnored(e.target)) return;
        if (spread(e.touches) < pinch0 * 0.7) {
          pinch0 = null;
          openMap();
        }
      },
      { passive: !webkitGestures }
    );
    // WebKit can also deliver proprietary gesture events for the same touches.
    if (webkitGestures) {
      for (const type of ["gesturestart", "gesturechange", "gestureend"]) addEventListener(type, cancelGesture, { passive: false, capture: true });
    }
    const endPinch = e => {
      if (e.touches.length < 2) {
        pinch0 = null;
        ownsPinch = false;
      }
    };
    // Reset even if the map opened mid-gesture and stopped the bubbling touchend.
    addEventListener("touchend", endPinch, { capture: true, passive: true });
    addEventListener(
      "touchcancel",
      () => {
        ownsPinch = false;
        tx = ty = pinch0 = null;
      },
      { capture: true, passive: true }
    );
    addEventListener(
      "touchend",
      e => {
        if (tx == null || e.touches.length || fz.open || smp.open || accessibility.open || shr.open || lobby || wizOpen()) return (tx = ty = null);
        const t = e.changedTouches[0],
          dx = t.clientX - tx,
          dy = t.clientY - ty;
        tx = ty = null;
        if (Math.abs(dx) < 10 && Math.abs(dy) < 10) {
          const target = e.target;
          if (!(target instanceof Element)) return;
          const tile = target.closest("[data-go]");
          if (tile instanceof HTMLElement && stage.contains(tile)) {
            if (e.cancelable) e.preventDefault();
            go(+tile.dataset.go);
          } else if (!e.defaultPrevented && !pageZoomed() && slides[cur]?.el.contains(target) &&
            !target.closest("a, button, label, summary, audio, video, [role=button], [role=link], [tabindex='0']") &&
            slides[cur].onNext && stepSlide(1, undefined, true)) {
            if (e.cancelable) e.preventDefault();
          }
        } else if (Math.abs(dy) > Math.abs(dx)) Math.abs(dy) > 50 && vstep(dy < 0 ? 1 : -1);
        else if (Math.abs(dx) > 50) dx < 0 ? next() : prev();
      },
      { passive: false }
    );
    // ---------- presenter ----------
    // P (or the kiosk dock's presenter button) opens a private presenter window, #<id>&presenter=<sid>: the same deck,
    // silent, with the live slide, the next slide, speaker notes, a clock, the elapsed time and controls. The two windows
    // talk over a BroadcastChannel named after the deck's path and <sid>, a random pairing id the opening audience window
    // keeps in sessionStorage (so either window can reload and re-pair): slide changes, the active tour or view, consumed
    // in-slide steps and slide keys, and drawings travel both ways, so annotations drawn in the presenter window appear on
    // the audience's clean kiosk view. Only that pair syncs: other tabs of the deck have no <sid> and join no channel.
    // While linked, the audience window's kiosk rotation holds (the presenter drives) until the presenter window closes.
    // Messages: hello (on load) is answered by here { n, v, ink } (the newcomer adopts that slide, view and drawings);
    // go { n }; view { v } (a tour or view key, or null; sent before the move it causes); step { d, n };
    // key { n, key, code, shiftKey }; ink { n, shapes }; inkd { n, shape } (a drag in progress, at most once a frame);
    // evd { n, i } (the Show evidence panel of slide n's i-th .evb button opened, or i -1 closed: both windows hold and
    // resume the slide together; see ---------- evidence ----------); bye (on pagehide).
    const ROLE = PRESENTER ? "presenter" : "audience";
    const SID_KEY = `cracktro-presenter:${location.pathname}`;
    const sidLoad = () => {
      try {
        return sessionStorage.getItem(SID_KEY) || "";
      } catch {
        return "";
      }
    };
    /** @type {BroadcastChannel | null} */
    let bc = null,
      sid = PRESENTER ? PRESENTER_SID : sidLoad(),
      peerN = -1, // the slide the peer window last reported, so an applied move is never echoed back
      pendingGo = null, // a peer move that arrived during a staged transition (redT)
      peerView = false, // applying a peer's view change: not sent back
      pw = null;
    // joins the pair's channel once a pairing id exists (an audience window creates one when it opens the presenter)
    function connect() {
      if (bc || !sid || EMBED || typeof BroadcastChannel !== "function") {
        if (!bc && sid) dbgPresenter("%s not joining the channel: %s", ROLE, EMBED ? "embedded deck" : "no BroadcastChannel");
        return;
      }
      dbgPresenter("%s joins the presenter channel", ROLE);
      bc = new BroadcastChannel(`${SID_KEY}:${sid}`);
      bc.addEventListener("message", onPeer);
    }
    function post(m, force = false) {
      if (!bc || !(linked || force)) return;
      try {
        bc.postMessage({ ...m, role: ROLE });
      } catch (error) {
        dbgPresenter("%s post %s failed: %s", ROLE, m.t, /** @type {any} */ (error)?.name);
      }
    }
    // finished drawings only; a drag in progress travels as inkd and joins the full state on pointerup
    const inkOf = s => (s.ink || []).map(g => g._shape).filter(Boolean);
    function inkSync(s) {
      if (linked) post({ t: "ink", n: slides.indexOf(s), shapes: inkOf(s) });
    }
    // a drag sends only its shape, at most once an animation frame
    let inkLiveQ = false;
    function inkLive() {
      if (!linked || inkLiveQ) return;
      inkLiveQ = true;
      requestAnimationFrame(() => {
        inkLiveQ = false;
        if (linked && inkDrag) post({ t: "inkd", n: slides.indexOf(inkDrag.s), shape: inkDrag.shape });
      });
    }
    // the peer's drag in progress: one reusable group, dropped when a full state, a move or a bye arrives
    let inkLiveG = null;
    function inkLiveShow(s, shape) {
      if (!s || !okShape(shape)) return;
      const layer = inkLayer(s);
      inkLiveG ||= document.createElementNS("http://www.w3.org/2000/svg", "g");
      if (inkLiveG.parentNode !== layer) layer.append(inkLiveG);
      inkShape(inkLiveG, shape);
    }
    const inkLiveDrop = () => inkLiveG?.remove();
    const okShape = v => Array.isArray(v) && v.length === 6 && (v[0] === "arrow" || v[0] === "box") && typeof v[1] === "string" && /^#[0-9a-f]{6}$/i.test(v[1]) && v.slice(2).every(Number.isFinite);
    // replaces a slide's drawings with a peer's (no rebroadcast)
    function inkSet(s, shapes) {
      if (!s || !Array.isArray(shapes)) return;
      inkLiveDrop();
      if (s.ink) {
        s.ink.forEach(g => g.remove());
        s.ink.length = 0;
      }
      const ok = shapes.filter(okShape);
      if (ok.length) {
        const layer = inkLayer(s);
        for (const shape of ok) {
          const g = /** @type {any} */ (document.createElementNS("http://www.w3.org/2000/svg", "g"));
          g._shape = shape.slice();
          inkShape(g, shape);
          layer.append(g);
          s.ink.push(g);
        }
      }
      paintInk();
    }
    function setLinked(on) {
      if (on === linked) return;
      dbgPresenter("%s %s", ROLE, on ? "linked to its peer" : "unlinked from its peer");
      linked = on;
      if (!on) {
        peerN = -1;
        pw = null;
      }
      pwb.setAttribute("aria-pressed", String(linked));
      if (!PRESENTER) kioskArm(); // linking holds the kiosk rotation; unlinking restarts its countdown
      paintLink();
    }
    function adopt(n) {
      peerN = n;
      if (redT) {
        dbgPresenter("peer move to slide %d deferred until the staged transition ends", n);
        pendingGo = n;
      } else if (n !== cur) {
        dbgPresenter("adopting peer slide %d (was %d)", n, cur);
        go(n);
      }
    }
    // called at the end of show(): apply a peer move that waited for a staged transition (the slide it replaces is never
    // reported), else report a local move
    function syncShow(n) {
      if (readingMode) return;
      if (pendingGo != null) {
        const p = pendingGo;
        pendingGo = null;
        if (p !== n) {
          dbgPresenter("applying deferred peer move to slide %d (shown %d)", p, n);
          return go(p);
        }
      }
      if (linked && n !== peerN && !pdfBusy && !vidRun) {
        peerN = n;
        post({ t: "go", n });
      }
    }
    // called by setView for a tour or view started, left or resumed here (not a jump out of one, which go reproduces)
    function syncView() {
      if (linked && !peerView && !readingMode) post({ t: "view", v: view?.key ?? null });
    }
    // applies a peer's tour or view key; its B resumes this window's own parked tour slide, now if it shows that slide,
    // else through the go that follows
    function applyView(v) {
      const key = typeof v === "string" ? v : null;
      if (key === (view?.key ?? null) && (key || !ret)) return;
      if (key && !view && ret?.view.key === key) return ret.n === cur && resumeTour();
      const i = key ? key.indexOf("=") : -1,
        nv = i > 0 ? viewFrom({ [key.slice(0, i)]: key.slice(i + 1) }) : null;
      if (!key || nv) setView(nv);
    }
    function onPeer({ data: m }) {
      if (!m || typeof m !== "object" || m.role === ROLE || lobby || (readingMode && m.t !== "bye")) {
        if (m && typeof m === "object" && m.role !== ROLE && m.t !== "inkd") dbgPresenter("%s ignored peer %s while %s", ROLE, m.t, lobby ? "in the lobby" : "reading");
        return;
      }
      peerView = true;
      try {
        onPeerMsg(m);
      } finally {
        peerView = false;
      }
    }
    function onPeerMsg(m) {
      const n = Number.isInteger(m.n) && m.n >= 0 && m.n < slides.length ? m.n : -1;
      // a drag in progress (inkd) arrives every frame: not logged
      if (m.t !== "inkd") dbgPresenter("%s got %s n=%s linked=%s", ROLE, m.t, m.n, linked);
      if (m.t === "hello") {
        // a (re)loaded peer starts fresh: reset this slide's steps and send the slide and drawings to adopt
        setLinked(true);
        peerN = -1;
        inkLiveDrop();
        evdDrop();
        if (cur >= 0) slides[cur].enter?.(1);
        post({ t: "here", n: cur, v: view?.key ?? null, ink: slides.map(s => (s.ink?.length ? inkOf(s) : null)) });
      } else if (m.t === "here") {
        setLinked(true);
        if (Array.isArray(m.ink)) m.ink.forEach((shapes, i) => shapes && slides[i] && inkSet(slides[i], shapes));
        applyView(m.v);
        if (n >= 0) adopt(n);
      } else if (!linked) return;
      else if (m.t === "bye") {
        inkLiveDrop();
        evdDrop();
        setLinked(false);
      } else if (m.t === "go" && n >= 0) {
        inkLiveDrop();
        evdDrop();
        adopt(n);
      } else if (m.t === "step" && n === cur && !redT) slides[cur][m.d < 0 ? "onPrev" : "onNext"]?.();
      else if (m.t === "key" && n === cur && !redT && typeof m.key === "string")
        slides[cur].onKey?.(
          /** @type {any} */ {
            key: m.key,
            code: String(m.code || ""),
            shiftKey: !!m.shiftKey,
            ctrlKey: false,
            metaKey: false,
            altKey: false,
            repeat: false,
            target: document.body,
            preventDefault() {},
            stopPropagation() {},
          }
        );
      else if (m.t === "view") applyView(m.v);
      else if (m.t === "ink" && n >= 0) inkSet(slides[n], m.shapes);
      else if (m.t === "inkd" && n >= 0) inkLiveShow(slides[n], m.shape);
      else if (m.t === "evd" && n >= 0) evdPeerMsg(n, m.i);
    }
    connect();
    addEventListener("pagehide", () => post({ t: "bye" }));
    function openPresenter() {
      if (PRESENTER || EMBED) return;
      if (typeof BroadcastChannel !== "function") {
        dbgPresenter("open refused: no BroadcastChannel");
        return toast("Presenter view needs a browser with BroadcastChannel");
      }
      if (pw && !pw.closed) {
        dbgPresenter("presenter window already open: focusing it");
        return pw.focus();
      }
      // linked to a presenter window this one did not open (it reloaded): reopening by name would reload that window
      if (linked) {
        dbgPresenter("open refused: already linked to a presenter window this one did not open");
        return toast("The presenter view is already open in another window");
      }
      if (!sid) {
        dbgPresenter("creating a pairing id");
        const r = new Uint8Array(8);
        if (globalThis.crypto?.getRandomValues) crypto.getRandomValues(r);
        else for (let i = 0; i < r.length; i++) r[i] = (Math.random() * 256) | 0;
        sid = Array.from(r, b => b.toString(16).padStart(2, "0")).join("");
        try {
          sessionStorage.setItem(SID_KEY, sid);
        } catch {}
        connect();
      }
      pwOpening = true;
      setTimeout(() => (pwOpening = false), 3000);
      pw = window.open(`${location.pathname}${location.search}${hashFor(cur)}&presenter=${sid}`, `cracktro-presenter-${sid}`, "popup,width=1280,height=800");
      dbgPresenter("presenter window opened=%s at slide %d", !!pw, cur);
      if (!pw) toast("Allow pop-ups to open the presenter view");
    }
    function toast(text) {
      skt.replaceChildren(text);
      skt.classList.add("on");
      clearTimeout(sktT);
      sktT = setTimeout(() => skt.classList.remove("on"), 2400);
    }

    // the presenter window's own chrome: a top bar over the live slide and a side panel
    const pvPos = h("span", { class: "prv-pos" }),
      pvTtl = h("span", { class: "prv-ttl" }),
      pvStT = h("span", {}),
      pvSt = h("span", { class: "prv-st", role: "status" }, h("i", { "aria-hidden": "true" }), pvStT),
      pvEl = h("span", { class: "prv-el", "aria-label": "Elapsed time" }, "0:00"),
      pvClk = h("span", { class: "prv-clk", "aria-label": "Clock" }),
      pvNt = h("div", { class: "prv-nt" }),
      pvNext = h("div", { class: "prv-next", "aria-label": "Next slide" }),
      pvNotes = h("div", { class: "prv-notes", "aria-label": "Speaker notes", tabindex: "0" });
    const PVI = {
      first: () => path("M6 5v14M19 5l-9 7 9 7z"),
      back: () => path("M15 5l-7 7 7 7"),
      step: () => path("M9 5l7 7-7 7"),
      last: () => path("M18 5v14M5 5l9 7-9 7z"),
      ...inkIcons,
    };
    const pvBtn = (label, icon, fn, attrs = {}) => {
      const b = h("button", { type: "button", "aria-label": label, title: label, ...attrs, onclick: fn });
      b.append(icon ? strokeIcon({ "aria-hidden": "true" }, PVI[icon]()) : label);
      return b;
    };
    // elapsed time, from the presenter window's opening; Pause (H) holds it, Reset (Shift+H) restarts it
    let pvStart = performance.now(),
      pvHeld = 0,
      pvSec = -1;
    const pvPauseT = held => `${held ? "Resume" : "Pause"} the elapsed time (H)`;
    const pvPause = pvBtn(
      "Pause",
      "",
      () => {
        const now = performance.now();
        if (pvHeld) pvStart += now - pvHeld;
        pvHeld = pvHeld ? 0 : now;
        pvPause.textContent = pvHeld ? "Resume" : "Pause";
        pvPause.setAttribute("aria-label", pvPause.textContent);
        pvPause.title = pvPauseT(pvHeld);
        pvEl.classList.toggle("paused", !!pvHeld);
        pvSec = -1;
        pvTick();
      },
      { title: pvPauseT(0), "aria-keyshortcuts": "H" }
    );
    const pvReset = pvBtn(
      "Reset",
      "",
      () => {
        pvStart = performance.now();
        if (pvHeld) pvHeld = pvStart;
        pvSec = -1;
        pvTick();
      },
      { title: "Reset the elapsed time (Shift+H)", "aria-keyshortcuts": "Shift+H" }
    );
    const pvDur = s => {
      const p = v => String(v).padStart(2, "0");
      return s >= 3600 ? `${Math.floor(s / 3600)}:${p(Math.floor(s / 60) % 60)}:${p(s % 60)}` : `${Math.floor(s / 60)}:${p(s % 60)}`;
    };
    // once a second from frame(): no timer of its own
    function pvTick() {
      const sec = Math.floor(((pvHeld || performance.now()) - pvStart) / 1000);
      if (sec === pvSec) return;
      pvSec = sec;
      pvEl.textContent = pvDur(Math.max(0, sec));
      pvClk.textContent = new Date().toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" });
    }
    const pvFirst = pvBtn("Previous slide (⌘/Alt+←)", "first", () => prev()),
      pvLast = pvBtn("Next slide (⌘/Alt+→)", "last", () => next());
    const pv = h(
      "aside",
      { class: "prv", "aria-label": "Presenter view" },
      h("div", { class: "prv-time" }, pvEl, h("div", { class: "prv-ctl" }, pvPause, pvReset), pvClk),
      h("h3", {}, "Next"),
      pvNext,
      pvNt,
      h("h3", {}, "Notes"),
      pvNotes,
      h(
        "div",
        { class: "prv-ctl", role: "toolbar", "aria-label": "Slide controls" },
        pvFirst,
        pvBtn("Previous step (←)", "back", () => stepPrev()),
        pvBtn("Next step (→)", "step", () => stepNext()),
        pvLast,
        h("span", { class: "gap" }),
        pvBtn("Draw arrows (Ctrl+2)", "arrow", () => setInk(inkTool === "arrow" ? null : "arrow"), { "data-ink": "arrow", "aria-pressed": "false" }),
        pvBtn("Draw boxes", "box", () => setInk(inkTool === "box" ? null : "box"), { "data-ink": "box", "aria-pressed": "false" }),
        pvBtn("Clear drawings (Esc)", "clear", () => inkClear(true))
      )
    );
    const pvStp = h("span", { class: "prv-stp" });
    const pvTop = h("div", { class: "prv-top" }, pvPos, pvStp, pvTtl, pvSt);
    function paintPresenterSteps(s) {
      pvStp.classList.toggle("end", !!s && s[0] >= s[1]);
      pvStp.replaceChildren(!s ? "" : s[0] >= s[1] ? `· step ${s[1]}/${s[1]} → next slide` : `· step ${s[0]}/${s[1]}`);
      pvStp.title = stpText;
    }
    for (const el of [pv, pvTop]) for (const t of ["touchstart", "touchend"]) el.addEventListener(t, e => e.stopPropagation(), { passive: true });
    pvNotes.addEventListener("keydown", e => ["ArrowDown", "ArrowUp", "PageDown", "PageUp", " "].includes(e.key) && e.stopPropagation());
    if (PRESENTER) {
      document.body.append(pvTop, pv);
      fit();
    }
    function paintLink() {
      if (!PRESENTER) return;
      pvSt.classList.toggle("on", linked);
      pvStT.textContent = linked ? "Audience connected" : "Waiting for the audience window";
    }
    paintLink();
    // the live stage fills the pane left of the panel, under the top bar
    function fitPresenter() {
      const pvw = Math.round(Math.min(innerWidth * 0.4, 620)),
        pad = 16,
        top = 44,
        aw = Math.max(1, innerWidth - pvw - 2 * pad),
        ah = Math.max(1, innerHeight - top - 2 * pad),
        s = Math.min(aw / W, ah / H);
      const root = document.documentElement.style;
      root.setProperty("--pvw", `${pvw}px`);
      root.setProperty("--pvs", String((pvw - 38) / W));
      fitS = s;
      fitC = [pad + aw / 2, top + pad + ah / 2];
      stage.style.left = `${fitC[0]}px`;
      stage.style.top = `${fitC[1]}px`;
      paintStage(false);
    }
    // A cloned slide repeats the live slide's ids: prefix them so they stay unique, and point the clone's own
    // url(#id), href="#id" and id-list references (gradients, markers, masks, clip paths, filters, <use>) at the copies.
    const PV_IDREFS = new Set(["aria-labelledby", "aria-describedby", "aria-controls", "aria-owns", "for"]);
    function pvIds(el) {
      const ids = new Set();
      for (const e of [el, ...el.querySelectorAll("[id]")])
        if (e.id) {
          ids.add(e.id);
          e.id = `pv-${e.id}`;
        }
      if (!ids.size) return;
      const url = v => v.replace(/url\(\s*(['"]?)#([^'")\s]+)\1\s*\)/g, (m, q, id) => (ids.has(id) ? `url(${q}#pv-${id}${q})` : m));
      for (const e of [el, ...el.querySelectorAll("*")]) {
        for (const a of Array.from(e.attributes)) {
          const v = a.value;
          if (a.localName === "href" && v[0] === "#") ids.has(v.slice(1)) && (a.value = `#pv-${v.slice(1)}`);
          else if (PV_IDREFS.has(a.name)) a.value = v.replace(/\S+/g, id => (ids.has(id) ? `pv-${id}` : id));
          else if (v.includes("url(")) a.value = url(v);
        }
        if (e.localName === "style" && e.textContent?.includes("url(")) e.textContent = url(e.textContent);
      }
    }
    // top bar, notes and a still of the next main-line slide (the slide a step past the last in-slide step opens)
    function paintPresenter(n) {
      if (!PRESENTER) return;
      const at = view ? view.order.indexOf(n) : n,
        len = view ? view.order.length : slides.length;
      pvPos.replaceChildren("Slide ", h("b", {}, String(at + 1)), ` / ${len}`);
      pvTtl.textContent = headingText(slides[n]) || slides[n].id;
      document.title = `Presenter · ${pvTtl.textContent}`;
      renderNotes(slides[n].notes || "", pvNotes, n);
      pvNotes.scrollTop = 0;
      pvFirst.disabled = prevTop(n) == null;
      const k = nextTop(n);
      pvLast.disabled = k == null;
      if (k == null) {
        pvNt.textContent = "";
        pvNext.style.background = "";
        pvNext.replaceChildren(h("div", { class: "prv-end" }, "End of deck"));
        return;
      }
      const s = slides[k],
        el = /** @type {HTMLElement} */ s.el.cloneNode(true);
      el.classList.remove("leaving", "fadeout", "up-in", "up-out", "down-in", "down-out");
      el.classList.add("active");
      el.querySelector(":scope > svg.cr-ink")?.remove();
      pvIds(el);
      // canvases clone blank: copy their pixels
      const from = s.el.querySelectorAll("canvas"),
        to = el.querySelectorAll("canvas");
      to.forEach((c, i) => {
        try {
          if (from[i]?.width && from[i].height) c.getContext("2d")?.drawImage(from[i], 0, 0);
        } catch {}
      });
      const base = THEME[s.group]?.base || [13, 17, 23];
      pvNext.style.background = `rgb(${base.join(",")})`;
      pvNext.replaceChildren(h("div", { class: "prv-ns", inert: "", "aria-hidden": "true", style: { width: `${W}px`, height: `${H}px` } }, el));
      pvNt.textContent = headingText(s) || s.id;
    }

    // #id selects a slide; a legacy numeric #N still opens the Nth slide and is rewritten to its #id.
    // &tour=<name> or &view=<payload> after it starts (or keeps) a tour; a slide outside the tour opens its first slide.
    // The share dialog's launch options (&kiosk, &sound, &cc, &voice = 1 or 0) apply once and leave the hash.
    const LAUNCH = ["kiosk", "sound", "cc", "voice"];
    const parseHash = () => {
      const [head, ...rest] = location.hash.slice(1).split("&"),
        q = {};
      for (const p of head.includes("=") ? [head, ...rest] : rest) {
        const k = p.indexOf("="),
          key = p.slice(0, k);
        if (k < 0 || (key !== "tour" && key !== "view" && key !== "skin" && !LAUNCH.includes(key))) continue;
        try {
          const value = decodeURIComponent(p.slice(k + 1));
          if (key === "tour") q.tour = value;
          else if (key === "skin") q.skin = value;
          else if (key === "view") q.view = value;
          else {
            const enabled = !/^(0|off|false|no)$/i.test(value);
            if (key === "kiosk") (q.launch ||= {}).kiosk = enabled;
            else if (key === "sound") (q.launch ||= {}).sound = enabled;
            else if (key === "cc") (q.launch ||= {}).cc = enabled;
            else if (key === "voice") (q.launch ||= {}).voice = enabled;
          }
        } catch {}
      }
      let id = head.includes("=") ? "" : head;
      try {
        id = decodeURIComponent(id);
      } catch {}
      return { id, q };
    };
    // Shared links carry the same state as query parameters (?slide=<id>&tour=...&kiosk=1): social sites such as
    // LinkedIn drop the #fragment of a posted URL. Without a hash, the last value of each deck key moves into it.
    // `embed` and `presenter` ride along (hashFor keeps them) but are read once at load, never as launch options.
    const DEEP = ["slide", "tour", "view", ...LAUNCH, "skin", "embed", "presenter"];
    const displayParam = p => {
      const mode = p.getAll("view").at(-1);
      return mode === "stage" || mode === "reading" ? mode : null;
    };
    const deepLink = parts => {
      let base = location.href.split("#")[0];
      // a query that queryToHash left in place (the URL also had a hash) must not repeat or contradict the parts
      const p = new URLSearchParams(location.search);
      if (DEEP.some(k => p.has(k))) {
        for (const k of DEEP) p.delete(k);
        base = location.href.split(/[?#]/)[0] + (p.size ? "?" + p : "");
      }
      return parts.length ? base + (base.includes("?") ? "&" : "?") + parts.join("&") : base;
    };
    const queryToHash = () => {
      if (location.hash.length > 1 || !location.search) return;
      const p = new URLSearchParams(location.search),
        last = k => p.getAll(k).at(-1),
        keys = displayParam(p) ? DEEP.filter(k => k !== "view") : DEEP;
      if (!keys.some(k => p.has(k))) return;
      const parts = p.has("slide") ? [encodeURIComponent(last("slide"))] : [];
      for (const k of keys.slice(1)) if (p.has(k)) parts.push(`${k}=${encodeURIComponent(last(k))}`);
      for (const k of keys) p.delete(k);
      const rest = p.toString();
      history.replaceState(null, "", location.pathname + (rest ? "?" + rest : "") + "#" + parts.join("&"));
    };
    const followHash = () => {
      queryToHash();
      const { id, q } = parseHash(),
        v = viewFrom(q);
      if ((v?.key ?? null) !== (view?.key ?? null)) setView(v);
      if (rebuilding) return;
      // a link's skin applies like a launch option (an embed never changes the viewer's saved pick)
      if (q.skin) setSkin(q.skin, !EMBED);
      let n = /^\d+$/.test(id) ? Math.max(0, Math.min(slides.length - 1, +id - 1)) : slides.findIndex(s => s.id === id);
      if (n < 0 || !vis(n)) n = firstVis();
      if (n === cur) history.replaceState(null, "", hashFor(n));
      else go(n);
      if (q.launch && !EMBED && !readingMode) launch(q.launch);
    };
    // an embedded slide stays on the slide it loaded with
    addEventListener("hashchange", () => EMBED || followHash());
    // Start, switch or (with null) leave a tour; dots, band-header tiles and the dock show only its slides.
    // Any call but a jump out of the tour (keep) forgets the return point.
    // Slides draw their engines once, so starting a tour that fixes another engine, or leaving one that fixed it,
    // reloads the deck on the new link: a hash already naming that view keeps its slide, else its first slide opens.
    function setView(v, keep = false) {
      if (rebuilding) return;
      if (!keep && tourEngineOf(v?.tour) !== awTourEngine) {
        rebuilding = true;
        const at = parseHash();
        let n = v && (at.q.tour === v.tour || (at.q.view && `view=${at.q.view}` === v.key)) ? slides.findIndex(s => s.id === at.id) : -1;
        if (n < 0 || (v && !v.set.has(n))) n = v ? Math.min(...v.set) : Math.max(cur, 0);
        view = v && { ...v, order: [...v.set].sort((a, b) => a - b) };
        syncView();
        history.replaceState(null, "", hashFor(n));
        location.reload();
        return;
      }
      view = v && { ...v, order: [...v.set].sort((a, b) => a - b) };
      if (!keep) ret = null;
      document.body.classList.toggle("touring", !!view);
      dotBtns.forEach((d, i) => d.classList.toggle("out", !vis(i)));
      [...dots.children].forEach((r, b) => r.classList.toggle("out", !slides.some((s, i) => s.band === b && vis(i))));
      for (const li of stage.querySelectorAll(".bh-row li[data-go]")) li.classList.toggle("out", !vis(+li.dataset.go));
      paintTourP();
      if (cur >= 0 && vis(cur)) chrome(cur);
      if (smpTiles) smpPaint();
      if (!keep) syncView();
    }
    // the pill names the tour in use or, after a jump out of one, the way back to it
    function paintTourP() {
      const v = view || ret?.view,
        kind = v?.tour ? "Tour" : "View";
      document.body.classList.toggle("tour-ret", !view && !!ret);
      tourT.textContent = v?.title || "";
      if (!view && ret) {
        const at = `${ret.view.order.indexOf(ret.n) + 1}/${ret.view.order.length}`;
        tourB.firstChild.textContent = "Back to";
        tourN.textContent = at;
        tourB.title = `Back to the ${kind.toLowerCase()} “${ret.view.title}” at ${at}, as you left it (B)`;
        tourB.setAttribute("aria-keyshortcuts", "B");
        tourX.setAttribute("aria-label", `Stay here and forget the way back to ${ret.view.title}`);
        tourX.title = "Forget the way back (X)";
      } else {
        tourB.firstChild.textContent = kind;
        tourB.title = view ? `${view.tour ? "Tour" : "Custom view"}: ${view.title}. Open the slide map (G)` : "Open the slide map (G)";
        tourB.setAttribute("aria-keyshortcuts", "G");
        tourX.setAttribute("aria-label", "Leave the tour and show all slides");
        tourX.title = "Show all slides (X)";
      }
      tourB.setAttribute("aria-label", tourB.title);
    }

    // ---------- search ----------
    // "/" (or Ctrl/Cmd+K, or the dock's search button) opens a full-screen dialog that fuzzy-searches every slide.
    // The index is precomputed once: each slide's title, its slides.md summary and keywords (the JSON-LD hasPart
    // description and keywords the docs build injects; absent on a plain static preview) and its body text plus speaker notes.
    // Matching is bounds-based: each query term must occur, letters in order, inside one window of a field, and the
    // window is bounded (at most one and a half times the term), so letters scattered through long notes never match.
    // The tightest window wins: forward from each occurrence of the first letter to the earliest end, then backward to
    // the latest start. Its bounds score the match (term length / window width, word-start and field bonuses) and mark it.
    /** @type {[string, number][]} */
    const FZ_FIELDS = [
      ["title", 3],
      ["keywords", 2.5],
      ["summary", 2],
      ["body", 1],
    ];
    let fzIndex = null,
      fzHits = [],
      fzSel = 0;
    const fzNorm = t => t.replace(/\s+/g, " ").trim();
    // visible slide text, one space between text nodes; per-letter headings (the title) and decorative aria-hidden parts are skipped
    const fzText = el => {
      const out = [],
        walk = document.createTreeWalker(el, NodeFilter.SHOW_TEXT, {
          acceptNode: n => (n.parentElement?.closest('.line, style, script, [aria-hidden="true"]') ? NodeFilter.FILTER_REJECT : NodeFilter.FILTER_ACCEPT),
        });
      while (walk.nextNode()) out.push(walk.currentNode.nodeValue);
      return out.join(" ");
    };
    const fzBuild = () => {
      let parts = [];
      for (const el of document.querySelectorAll('script[type="application/ld+json"]')) {
        try {
          const d = JSON.parse(el.textContent);
          if (d?.["@type"] === "PresentationDigitalDocument" && Array.isArray(d.hasPart)) parts = d.hasPart;
        } catch {}
      }
      return slides.map((s, i) => {
        const part = parts.find(p => typeof p?.url === "string" && p.url.endsWith(`#${s.id}`)) || parts.find(p => p?.position === i + 1),
          title = headingText(s) || part?.name || `Slide ${i + 1}`,
          summary = fzNorm(locks.has(s) ? "" : part?.description || ""),
          keywords = fzNorm(!locks.has(s) && typeof part?.keywords === "string" ? part.keywords : ""),
          body = fzNorm(`${fzText(s.el)} ${s.notes || ""}`);
        return {
          n: i,
          band: BANDS[s.group]?.title || "",
          title,
          summary,
          keywords,
          body,
          notes: fzNorm(s.notes || ""),
          lc: { title: title.toLowerCase(), keywords: keywords.toLowerCase(), summary: summary.toLowerCase(), body: body.toLowerCase() },
        };
      });
    };
    const fzBounds = fuzzyBounds,
      fzScore = fuzzyScore;
    const fzSearch = q => {
      const terms = q.toLowerCase().split(/\s+/).filter(Boolean).slice(0, 8);
      if (!terms.length) return fzIndex.map(r => ({ r, score: 0, marks: {} }));
      // "#12" jumps straight to slide 12; a bare "12" also matches text and ranks slide 12 first
      const num = /^(#?)(\d+)$/.exec(q.trim());
      if (num?.[1]) return fzIndex.filter(r => r.n + 1 === +num[2]).map(r => ({ r, score: 1, marks: {} }));
      const hits = [];
      for (const r of fzIndex) {
        let score = 0;
        const marks = { title: [], keywords: [], summary: [], body: [] };
        for (const term of terms) {
          let best = 0;
          for (const [f, w] of FZ_FIELDS) {
            const bd = r.lc[f] && fzBounds(r.lc[f], term);
            if (!bd) continue;
            marks[f].push(bd);
            best = Math.max(best, w * fzScore(r.lc[f], bd, term.length));
          }
          if (!best) {
            score = 0;
            break;
          }
          score += best;
        }
        if (num && +num[2] === r.n + 1) score += 100;
        if (score) hits.push({ r, score, marks });
      }
      return hits.sort((a, b) => b.score - a.score || a.r.n - b.r.n).slice(0, 60);
    };
    // text with <mark>s over the (merged) bounds, built as DOM nodes, never as HTML
    const fzMark = (text, bounds) => {
      const out = [];
      let at = 0;
      for (const [b, e] of [...bounds].sort((x, y) => x[0] - y[0])) {
        const s = Math.max(b, at);
        if (e <= s) continue;
        if (s > at) out.push(text.slice(at, s));
        out.push(h("mark", {}, text.slice(s, e)));
        at = e;
      }
      if (at < text.length) out.push(text.slice(at));
      return out;
    };
    // the line under the title: the summary when it matched (or nothing else did), else a body excerpt around the first match
    const fzLine = ({ r, marks }) => {
      if (r.summary && (marks.summary?.length || !marks.body?.length)) return fzMark(r.summary, marks.summary || []);
      if (!marks.body?.length) return r.notes.slice(0, 220);
      const first = Math.min(...marks.body.map(m => m[0])),
        from = Math.max(0, first - 60),
        to = Math.min(r.body.length, first + 160);
      const inner = marks.body.filter(([b, e]) => b >= from && e <= to).map(([b, e]) => [b - from, e - from]);
      return [from ? "…" : "", ...fzMark(r.body.slice(from, to), inner), to < r.body.length ? "…" : ""];
    };
    // one tag per keyword that holds a match, with the match marked; keywords are joined by ", " in the index
    const fzKeys = ({ r, marks }) => {
      const out = [];
      if (!marks.keywords?.length) return out;
      let at = 0;
      for (const key of r.keywords.split(", ")) {
        const end = at + key.length,
          inner = marks.keywords.filter(([b, e]) => b >= at && e <= end).map(([b, e]) => [b - at, e - at]);
        if (inner.length) out.push(h("span", { class: "fz-k" }, ...fzMark(key, inner)));
        at = end + 2;
      }
      return out;
    };
    const fzIn = h("input", {
      type: "search",
      class: "fz-in",
      placeholder: "Search slides",
      autocomplete: "off",
      spellcheck: false,
      "aria-label": "Search slides",
      role: "combobox",
      "aria-expanded": "true",
      "aria-controls": "fz-list",
      "aria-autocomplete": "list",
    });
    const fzList = h("ul", { class: "fz-list", id: "fz-list", role: "listbox", "aria-label": "Matching slides" });
    const fzSt = h("div", { class: "fz-st", "aria-live": "polite" });
    const fz = h(
      "dialog",
      { class: "fz", "aria-label": "Search slides" },
      h(
        "div",
        { class: "fz-box" },
        h("div", { class: "fz-bar" }, fzIn, h("button", { class: "fz-x", type: "button", "aria-label": "Close search (Esc)", "aria-keyshortcuts": "Escape", title: "Close search (Esc)", onclick: () => fz.close() }, "Esc")),
        fzSt,
        fzList
      )
    );
    document.body.append(fz);
    const fzPaint = () => {
      [...fzList.children].forEach((li, i) => li.setAttribute("aria-selected", i === fzSel ? "true" : "false"));
      const li = fzList.children[fzSel];
      if (li) {
        fzIn.setAttribute("aria-activedescendant", li.id);
        li.scrollIntoView({ block: "nearest" });
      } else fzIn.removeAttribute("aria-activedescendant");
    };
    const fzRender = () => {
      fzHits = fzSearch(fzIn.value);
      fzSel = 0;
      fzList.replaceChildren(
        ...fzHits.map((hit, i) =>
          h(
            "li",
            { id: `fz-o-${i}`, role: "option", onclick: () => fzPick(i), onmousemove: () => fzSel !== i && ((fzSel = i), fzPaint()) },
            h("span", { class: "fz-n" }, String(hit.r.n + 1).padStart(2, "0")),
            h(
              "div",
              { class: "fz-t" },
              ...fzMark(hit.r.title, hit.marks.title || []),
              hit.r.band && hit.r.band !== hit.r.title ? h("span", { class: "fz-b" }, hit.r.band) : null,
              // matched keywords explain hits whose title, summary and text do not show the query
              ...fzKeys(hit)
            ),
            h("div", { class: "fz-s" }, fzLine(hit))
          )
        )
      );
      fzSt.textContent = fzIn.value.trim()
        ? fzHits.length
          ? `${fzHits.length} matching slide${fzHits.length === 1 ? "" : "s"} · ↑↓ to choose, Enter to open`
          : "No slides match"
        : `${fzHits.length} slides · type to search titles, keywords, summaries and slide text`;
      fzPaint();
    };
    function fzPick(i) {
      const hit = fzHits[i];
      if (!hit) return;
      fz.close();
      go(hit.r.n);
    }
    function openSearch() {
      if (fz.open) return;
      fzIndex ??= fzBuild();
      fz.showModal();
      fzIn.select();
      fzRender();
    }
    fzIn.addEventListener("input", fzRender);
    fz.addEventListener("keydown", e => {
      if (e.key === "ArrowDown" || e.key === "ArrowUp") {
        e.preventDefault();
        if (fzHits.length) ((fzSel = (fzSel + (e.key === "ArrowDown" ? 1 : -1) + fzHits.length) % fzHits.length), fzPaint());
      } else if (e.key === "Enter" && e.target === fzIn) {
        e.preventDefault();
        fzPick(fzSel);
      } else if (e.key === "Escape") {
        // close explicitly: browsers may ignore a repeated Escape without fresh user activation
        e.preventDefault();
        fz.close();
      }
    });
    // a click on the dialog's own surface (outside the search box) closes it
    fz.addEventListener("click", e => e.target === fz && fz.close());
    // closing returns focus to the opener; drop it so Space and Enter go back to driving the deck
    fz.addEventListener("close", () => {
      /** @type {any} */
      const active = document.activeElement;
      if (!tmr.open) active?.blur?.();
    });
    for (const t of ["touchstart", "touchend"]) fz.addEventListener(t, e => e.stopPropagation(), { passive: true });

    // ---------- timer ----------
    // ZoomIt-style break timer: Ctrl+3 (ZoomIt's key), or a length in the slide map's Break timer row, opens a
    // full-screen countdown over the blurred deck. ↑/→ (or wheel up) add a minute, ↓/← take one off, Space pauses,
    // R restarts, T turns the ticking off or on, Esc or Ctrl+3 closes. With sound on it ticks every second (the
    // talk's `sound.clock.tick`, scheduled on the audio clock so the beat is even) and rings at zero, then counts the
    // overtime up beside "Time's up". Time comes from Date.now(), so a throttled tab stays exact; the interval runs
    // only while the timer is open. The last length and the tick choice are remembered.
    const TMR_TICK_KEY = storeKey("aw-timer-tick"),
      TMR_KEY = storeKey("aw-timer"),
      TMR_PRESETS = [5, 10, 15, 20, 30],
      TMR_MIN = 60000,
      TMR_MAX = 99 * TMR_MIN;
    let tmrMin = 10,
      tmrTotal = TMR_MIN,
      tmrEnd = 0,
      tmrLeft = 0,
      tmrPaused = false,
      tmrRang = false,
      tmrIv = null,
      tmrWheel = 0,
      tmrTick = true,
      tmrBeat = -1; // the last whole second whose tick is scheduled
    try {
      const v = Math.round(+localStorage.getItem(TMR_KEY));
      if (v >= 1 && v <= 99) tmrMin = v;
      tmrTick = localStorage.getItem(TMR_TICK_KEY) !== "0";
    } catch {}
    const tmrRem = () => (tmrPaused ? tmrLeft : tmrEnd - Date.now());
    const tmrFmt = ms => {
      const s = Math.floor(ms / 1000);
      return `${Math.floor(s / 60)}:${String(s % 60).padStart(2, "0")}`;
    };
    // wall-clock end, rounded up to the minute so "back at" is never early
    const tmrWall = t => new Date(Math.ceil(t / TMR_MIN) * TMR_MIN).toLocaleTimeString([], { hour: "numeric", minute: "2-digit" });
    const tmrDial = h("div", { class: "tmr-dial" });
    tmrDial.append(svgElement("svg", { viewBox: "0 0 100 100", "aria-hidden": "true" },
      svgElement("circle", { class: "cr-tmr-tr", cx: 50, cy: 50, r: 46 }), svgElement("circle", { class: "cr-tmr-arc", cx: 50, cy: 50, r: 46, pathLength: 1 })));
    const tmrArc = tmrDial.querySelector(".cr-tmr-arc");
    const tmrKind = h("p", { class: "tmr-k" }, "Break");
    const tmrTime = h("p", { class: "tmr-n", role: "timer" });
    const tmrSub = h("p", { class: "tmr-s", "aria-live": "polite" });
    tmrDial.append(h("div", { class: "tmr-c" }, tmrKind, tmrTime, tmrSub));
    const tmrBtn = (text, keys, title, fn) => h("button", { class: "tmr-b", type: "button", title, "aria-keyshortcuts": keys, onclick: fn }, text);
    const tmrPause = tmrBtn("Pause", "Space", "Pause or resume (Space)", () => tmrToggle());
    const tmrTickBtn = tmrBtn("Tick", "T", "Ticking sound on or off (T); M mutes all sound", () => tmrTickToggle());
    tmrTickBtn.hidden = !sfx.clock?.tick;
    const tmr = h(
      "dialog",
      { class: "tmr", tabIndex: -1, "aria-label": "Break timer" },
      h(
        "div",
        { class: "smp-bar" },
        h("h2", { class: "smp-h" }, "Break timer"),
        h("button", { class: "fz-x", type: "button", "aria-label": "Close timer (Esc)", "aria-keyshortcuts": "Escape Control+3", title: "Close timer (Esc or Ctrl+3)", onclick: () => tmrClose() }, "Esc")
      ),
      h(
        "div",
        { class: "tmr-body" },
        tmrDial,
        h(
          "div",
          { class: "tmr-bar", role: "group", "aria-label": "Timer controls" },
          tmrBtn("−1 min", "ArrowDown", "One minute less (↓ or ←)", () => tmrAdd(-1)),
          tmrPause,
          tmrBtn("Restart", "R", "Restart (R)", () => tmrStart(tmrTotal / TMR_MIN)),
          tmrBtn("+1 min", "ArrowUp", "One minute more (↑ or →)", () => tmrAdd(1)),
          tmrTickBtn
        ),
        h("p", { class: "tmr-hint" }, "↑ ↓ or the wheel: a minute more or less · Space: pause · R: restart · T: tick · Esc: close")
      )
    );
    document.body.append(tmr);
    function tmrPaint() {
      const rem = tmrRem(),
        over = rem <= 0;
      if (over && !tmrRang) {
        tmrRang = true;
        if (sfx.clock?.ring) sfx.clock.ring();
        else (sfx.touch?.(), sfx.notify?.(true)); // touch reopens the in-slide sound window, long gone after a break
      }
      // tick on each whole second still to come, a little ahead on the audio clock so a late frame keeps the beat
      const beat = Math.floor(rem / 1000);
      if (tmrTick && !tmrPaused && beat >= 1 && beat !== tmrBeat && rem - beat * 1000 < 250 && tmr.open) {
        tmrBeat = beat;
        sfx.clock?.tick?.(beat, (rem - beat * 1000) / 1000);
      }
      // the countdown rounds up (10:00 at the start, 0:00 only at zero); the overtime counts whole seconds
      const text = over ? `+${tmrFmt(-rem)}` : tmrFmt(rem + 999),
        sub = over ? "Time's up" : tmrPaused ? "Paused" : `Back at ${tmrWall(tmrEnd)}`;
      if (tmrTime.textContent !== text) tmrTime.textContent = text;
      if (tmrSub.textContent !== sub) tmrSub.textContent = sub;
      tmrArc.style.strokeDashoffset = over ? "0" : (1 - rem / tmrTotal).toFixed(4);
      tmr.classList.toggle("over", over);
      tmr.classList.toggle("paused", tmrPaused && !over);
      tmrPause.textContent = tmrPaused ? "Resume" : "Pause";
      tmrTickBtn.setAttribute("aria-pressed", String(tmrTick));
    }
    function tmrTickToggle() {
      tmrTick = !tmrTick;
      try {
        localStorage.setItem(TMR_TICK_KEY, tmrTick ? "1" : "0");
      } catch {}
      tmrPaint();
    }
    function tmrSet(rem) {
      if (tmrPaused) tmrLeft = rem;
      else tmrEnd = Date.now() + rem;
      tmrMin = Math.max(1, Math.round(tmrTotal / TMR_MIN));
      try {
        localStorage.setItem(TMR_KEY, String(tmrMin));
      } catch {}
      tmrPaint();
    }
    function tmrStart(min) {
      tmrTotal = Math.min(99, Math.max(1, Math.round(min))) * TMR_MIN;
      tmrPaused = tmrRang = false;
      tmrBeat = -1;
      tmrSet(tmrTotal);
    }
    // a minute more or less; after zero, a minute more starts a fresh one-minute countdown
    function tmrAdd(d) {
      let rem = tmrRem();
      if (d > 0) {
        if (rem <= 0) ((rem = 0), (tmrTotal = 0), (tmrRang = false));
        tmrTotal = Math.min(TMR_MAX, tmrTotal + TMR_MIN);
        rem = Math.min(tmrTotal, rem + TMR_MIN);
      } else {
        if (rem <= TMR_MIN) return;
        rem -= TMR_MIN;
        tmrTotal = Math.max(rem, tmrTotal - TMR_MIN);
      }
      tmrSet(rem);
      tmrSlide(d);
    }
    // a minute more slides the new time in from the right, a minute less from the left (→ and ←, as in the deck)
    function tmrSlide(/** @type {number} */ d) {
      if (reducedMotion() || typeof tmrTime.animate !== "function") return;
      tmrTime.animate([{ opacity: 0, transform: `translateX(${d > 0 ? 40 : -40}%)` }, { opacity: 1, transform: "none" }], {
        duration: 400,
        easing: "cubic-bezier(.26,.86,.44,.985)",
      });
    }
    function tmrToggle() {
      if (tmrPaused) ((tmrEnd = Date.now() + tmrLeft), (tmrPaused = false));
      else ((tmrLeft = tmrRem()), (tmrPaused = true));
      tmrPaint();
    }
    // Opening and closing animate as a View Transition where the browser has one; under reduced motion (OS setting,
    // Q or motion=0), in a hidden tab or without the API the dialog opens and closes at once. The update runs exactly
    // once; a newer transition skips an older one with an expected AbortError, and the class stays until the last ends.
    let tmrVtLive = 0;
    function tmrMotion(/** @type {() => void} */ update) {
      const d = document;
      if (typeof d.startViewTransition !== "function" || reducedMotion() || d.hidden) return update();
      const root = d.documentElement;
      let ran = false;
      const once = () => {
        if (ran) return;
        ran = true;
        update();
      };
      /** @type {Set<unknown>} */
      const seen = new Set();
      const report = (/** @type {unknown} */ e) => {
        if ((e instanceof DOMException && e.name === "AbortError") || seen.has(e)) return;
        seen.add(e);
        console.error("cracktro: timer transition failed", e);
      };
      const end = () => {
        if (--tmrVtLive <= 0) ((tmrVtLive = 0), root.classList.remove("tmr-vt"));
        try {
          once();
        } catch (e) {
          report(e);
        }
      };
      tmrVtLive++;
      root.classList.add("tmr-vt");
      /** @type {ViewTransition} */
      let vt;
      try {
        vt = d.startViewTransition(once);
      } catch (e) {
        report(e);
        end();
        return;
      }
      vt.updateCallbackDone.catch(report);
      vt.ready.catch(report);
      vt.finished.then(end, end);
    }
    // kiosk mode keeps running under the timer: its rotation holds while the dialog is open (see kioskArm)
    function openTimer(min = tmrMin) {
      if (EMBED || lobby) return;
      for (const d of [fz, smp, shr]) if (d.open) d.close();
      tmrStart(min);
      // keys go to the dialog, not the first button, so Space pauses instead of pressing it
      const show = () => {
        if (!tmr.open) tmr.showModal();
        tmr.focus({ preventScroll: true });
      };
      if (tmr.open) show();
      else tmrMotion(show);
      clearInterval(tmrIv);
      tmrIv = setInterval(tmrPaint, 100);
    }
    function tmrClose() {
      if (tmr.open) tmrMotion(() => tmr.open && tmr.close());
    }
    function tmrKey(e) {
      /** @type {any} */
      const target = e.target;
      const k = e.key;
      if (e.ctrlKey && !e.altKey && !e.metaKey && (e.code === "Digit3" || k === "3")) {
        e.preventDefault();
        e.stopPropagation(); // else the window's Ctrl+3 reopens it
        tmrClose();
        return;
      }
      if (k === "Escape") {
        // closed here (not natively) so it can animate; the window must not see it (notes, ink, kiosk take Escape)
        e.preventDefault();
        e.stopPropagation();
        tmrClose();
        return;
      }
      if (e.ctrlKey || e.metaKey || e.altKey || ((k === " " || k === "Enter") && target.closest?.("button"))) return;
      if (k === "ArrowUp" || k === "ArrowRight") tmrAdd(1);
      else if (k === "ArrowDown" || k === "ArrowLeft") tmrAdd(-1);
      else if (k === " ") tmrToggle();
      else if ((k === "r" || k === "R") && !e.repeat) tmrStart(tmrTotal / TMR_MIN);
      else if ((k === "t" || k === "T") && !e.repeat && !tmrTickBtn.hidden) tmrTickToggle();
      else if ((k === "m" || k === "M") && !e.repeat) toggleSound();
      else return;
      e.preventDefault();
    }
    tmr.addEventListener("keydown", tmrKey);
    tmr.addEventListener(
      "wheel",
      e => {
        e.preventDefault();
        tmrWheel += e.deltaMode === 1 ? e.deltaY * 33 : e.deltaY;
        while (Math.abs(tmrWheel) >= 100) {
          tmrAdd(tmrWheel < 0 ? 1 : -1);
          tmrWheel -= Math.sign(tmrWheel) * 100;
        }
      },
      { passive: false }
    );
    tmr.addEventListener("close", () => {
      clearInterval(tmrIv);
      tmrIv = null;
      tmrWheel = 0;
      /** @type {any} */
      const active = document.activeElement;
      if (!readingMode) active?.blur?.();
      // a kiosk slide gets a full dwell after the break
      kioskArm();
    });
    for (const t of ["touchstart", "touchend"]) tmr.addEventListener(t, e => e.stopPropagation(), { passive: true });

    // ---------- public citations ----------
    /** @returns {CracktroDeck.Citation[]} */
    function citations(n) {
      const s = slides[n];
      return s && !locks.has(s) ? publishedReading?.[s.id]?.bibliography || [] : [];
    }
    const isBibliography = n => n === autoBibliography || (!locks.has(slides[n]) && publishedReading?.[slides[n].id]?.bibliographyIndex);
    const sourceNumbers = new Map();
    slides.forEach((_, n) => citations(n).forEach(({ ref }) => {
      if (!sourceNumbers.has(ref)) sourceNumbers.set(ref, sourceNumbers.size + 1);
    }));
    const bibDialog = h("dialog", { class: "evd cr-bib-dialog", "aria-labelledby": "cr-bib-title" });
    function openBibliography() {
      const close = h("button", { class: "fz-x", type: "button", onclick: () => bibDialog.close() }, "Close · Esc");
      bibDialog.replaceChildren(h("div", { class: "evd-b" },
        h("div", { class: "evd-bar" }, h("h2", { class: "evd-t", id: "cr-bib-title" }, "Bibliography"), close),
        bibliographyIndex({ dialog: true })
      ));
      bibDialog.showModal();
      bibDialog.querySelector("input")?.focus();
    }
    if (sourceNumbers.size) {
      document.body.append(bibDialog);
      bibDialog.addEventListener("click", e => { if (e.target === bibDialog) bibDialog.close(); });
      if (!EMBED && !PRESENTER) registerToolbarButton({
        id: "cr-bibliography", label: "Browse bibliography", onClick: openBibliography,
        icon: ["M2 4h6a5 5 0 0 1 4 2 5 5 0 0 1 4-2h6v15h-6a5 5 0 0 0-4 2 5 5 0 0 0-4-2H2zm2 2v11h4l3 .5V7L8 6zm16 0h-4l-3 1v10.5l3-.5h4z"],
      });
    }
    /** @param {CracktroDeck.Citation} cite */
    function sourceInfo({ record: r, ref }) {
      const names = r.author || r.editor || [];
      const formatName = a => a.literal || [a.given, a["dropping-particle"], a["non-dropping-particle"], a.family, a.suffix].filter(Boolean).join(" ");
      const authors = names.map(formatName);
      const year = r.issued?.["date-parts"]?.[0]?.[0] || r.issued?.literal || r.issued?.raw;
      const name = names[0]?.family || authors[0] || ref;
      const short = [name + (authors.length > 1 ? " et al." : ""), year].filter(Boolean).join(", ");
      const formatDate = date => date?.["date-parts"]?.map(parts => parts.map(part => String(part).padStart(2, "0")).join("-")).join("–");
      const accessed = formatDate(r.accessed);
      const detail = [
        authors.join(", ") + (!r.author && r.editor ? " (ed.)" : ""), r.author && r.editor && `Edited by ${r.editor.map(formatName).join(", ")}`,
        formatDate(r.issued) || year, r["container-title"], r["collection-title"], r.publisher, r["publisher-place"],
        r.volume && `Vol. ${r.volume}`, r.issue && `Issue ${r.issue}`, r.number && `No. ${r.number}`, r.edition && `Edition ${r.edition}`,
        r.page && `pp. ${r.page}`, r.version && `Version ${r.version}`, r.archive_location && `${r.archive || "Archive"}: ${r.archive_location}`,
        r.type, r.genre, r.language, ...["ISBN", "ISSN", "PMID", "PMCID"].map(key => r[key] && `${key} ${r[key]}`), accessed && `Accessed ${accessed}`,
      ].filter(Boolean).join(" · ");
      const links = [];
      if (r.DOI) links.push(`https://doi.org/${r.DOI.replace(/^https?:\/\/(?:dx\.)?doi\.org\//i, "")}`);
      if (r.URL && /^https?:\/\//i.test(r.URL) && URL.canParse(r.URL) && !links.includes(r.URL)) links.push(r.URL);
      return { short, detail, links };
    }
    function copyCitation(text) {
      const status = h("span", { role: "status" });
      const field = h("textarea", { readOnly: true, hidden: true, rows: 3, value: text, "aria-label": "Citation to copy" });
      const button = h("button", { type: "button", onclick: async () => {
        try {
          await navigator.clipboard.writeText(text);
          status.textContent = "Copied";
          field.hidden = true;
        } catch {
          status.textContent = "Copy the selected citation manually.";
          field.hidden = false;
          field.focus();
          field.select();
        }
      } }, "Copy citation");
      return h("div", { class: "cr-bib-copy" }, button, status, field);
    }
    /** @param {CracktroDeck.Citation} cite */
    function sourceEntry(cite, index = false, copy = !EMBED) {
      const { detail, links } = sourceInfo(cite);
      const text = [cite.record.title || cite.ref, detail, ...links, !index && cite.locator].filter(Boolean).join(". ");
      return h("article", { class: "cr-bib-item", "data-ref": cite.ref },
        h("strong", {}, `[${sourceNumbers.get(cite.ref)}] ${cite.record.title || cite.ref}`),
        detail ? h("div", {}, detail) : null,
        links.map(href => h("div", {}, h("a", { href, target: "_blank", rel: "noopener noreferrer" }, href))),
        !pdfBusy && copy ? copyCitation(text) : null
      );
    }
    /** @param {CracktroDeck.Citation} c */
    function sourceUse(c) {
      return h("div", { class: "cr-bib-use" },
        h("b", {}, [c.role, c.locator, c.step && `Step ${c.step}`, c.element && `#${c.element}`,
          c.evidence && `Evidence: ${c.evidence}`, c.measurement && `Measurement: ${c.measurement}`].filter(Boolean).join(" · ")),
        c.claim ? h("div", {}, `Claim: ${c.claim}`) : null,
        c.note ? h("div", {}, c.note) : null);
    }
    function sourceList(n) {
      return h("section", { class: "cr-bib-list" }, h("h2", {}, "References"), citations(n).map(c => {
        const entry = sourceEntry(c);
        entry.append(sourceUse(c));
        return entry;
      }));
    }
    function bibliographyDownloads() {
      if (EMBED || pdfBusy) return [];
      const records = new Map(), entries = new Map();
      slides.forEach((s, n) => {
        for (const { ref, record } of citations(n)) {
          records.set(ref, record);
          const tex = publishedReading?.[s.id]?.bibliographyBibtex?.[ref];
          if (tex) entries.set(ref, tex);
        }
      });
      if (!records.size) return [];
      const link = (format, badge, file, type, text) => h("a", {
        class: "cr-bib-download", href: `data:${type};charset=utf-8,${encodeURIComponent(text)}`,
        download: file, title: `Download ${format}`, "aria-label": `Download ${format}`,
      }, strokeIcon({ "aria-hidden": "true" }, path("M12 3v12m-5-5 5 5 5-5M5 16v4h14v-4")), badge);
      const links = [link("CSL-JSON", "CSL", "bibliography.csl.json", "application/json", `${JSON.stringify([...records.values()], null, 2)}\n`)];
      if (entries.size === records.size) links.push(link("BibTeX", "BIB", "bibliography.bib", "text/plain",
        [...records.keys()].map(ref => entries.get(ref)).join("\n")));
      return links;
    }
    function bibliographyIndex({ dialog = false, selection = null, copy = dialog || !EMBED } = {}) {
      const works = new Map();
      const groups = new Set();
      slides.forEach((s, i) => {
        if ((selection && !selection.has(i)) || (EMBED && !isBibliography(cur) && i !== cur)) return;
        for (const c of citations(i)) {
          groups.add(s.group);
          if (!works.has(c.ref)) works.set(c.ref, { entry: sourceEntry(c, true, copy), uses: new Map() });
          const { uses } = works.get(c.ref);
          if (!uses.has(i)) uses.set(i, []);
          uses.get(i).push(c);
        }
      });
      const entries = [];
      for (const { entry, uses } of works.values()) {
        for (const [i, refs] of uses) {
          const s = slides[i], label = `${rowName(s.group)} · ${i + 1}. ${readHeading(s)}`;
          const back = EMBED ? label : h("a", { href: hashFor(i), onclick: e => {
            if (e.ctrlKey || e.metaKey || e.shiftKey || e.altKey) return;
            e.preventDefault();
            if (dialog) bibDialog.close();
            if (readingMode) readGo(i);
            else go(i);
          } }, label);
          entry.append(h("div", { class: "cr-bib-back", "data-slide-index": i }, back, refs.map(sourceUse)));
        }
        entries.push(entry);
      }
      const count = h("span", { role: "status" });
      const search = h("input", { type: "search", placeholder: "Search references", "aria-label": "Search references" });
      const scope = h("select", { "aria-label": "Bibliography scope" },
        h("option", { value: "" }, "All slides"),
        citations(cur).length ? h("option", { value: "current" }, "This slide") : null,
        [...groups].map(group => h("option", { value: `band:${group}` }, rowName(group))));
      const list = h("div", { class: `cr-bib-results${!pdfBusy && entries.length === 2 ? " pair" : ""}`, role: "region", "aria-label": "References", tabIndex: 0 }, entries);
      const filter = () => {
        const terms = search.value.toLowerCase().split(/\s+/).filter(Boolean);
        let total = 0;
        for (const item of entries) {
          let inScope = false;
          let text = item.dataset.ref;
          for (const child of item.children) {
            if (child.classList.contains("cr-bib-back")) {
              const i = Number(child.dataset.slideIndex);
              child.hidden = !!scope.value && (scope.value === "current" ? i !== cur : `band:${slides[i].group}` !== scope.value);
              if (!child.hidden) inScope = true;
            }
            if (terms.length && !child.hidden) text += ` ${child.textContent.toLowerCase()}`;
          }
          text = text.toLowerCase();
          item.hidden = !inScope || !terms.every(term => text.includes(term));
          if (!item.hidden) total++;
        }
        count.textContent = total ? `${total} reference${total === 1 ? "" : "s"}` : "No references found";
        list.scrollTop = 0;
      };
      search.addEventListener("input", filter);
      scope.addEventListener("change", filter);
      filter();
      return h("div", { class: "cr-bib-index" }, (dialog || !EMBED) && !pdfBusy ? h("div", { class: "cr-bib-controls" }, search, dialog && !EMBED ? scope : null, count) : null, list);
    }
    function paintCitations(n, step) {
      const refs = citations(n).filter(c => c.display === "inline" || c.display === "footer");
      if (!refs.length) return;
      const root = slides[n].el;
      let footer = root.querySelector(".cr-bib-footer");
      if (!footer) {
        footer = h("div", { class: "cr-bib-footer" });
        root.append(footer);
        refs.forEach(c => {
          const target = c.element && c.display !== "footer" && root.querySelector(`#${CSS.escape(c.element)}`);
          const inline = target instanceof HTMLElement && !target.closest("a, button, input, select, textarea, [role=button]");
          const { short } = sourceInfo(c);
          const number = `[${sourceNumbers.get(c.ref)}]`;
          const text = inline ? number : `${number} ${short}`;
          const trigger = h(EMBED ? "span" : "button", {
            class: "cr-cite", "data-step-citation": c.step || 0, title: c.record.title,
            ...(!EMBED && { type: "button", "aria-haspopup": "dialog", "aria-label": `Show reference ${number}: ${c.record.title}`,
              onclick: e => { e.stopPropagation(); evidenceShow?.(evidenceCfg.get(trigger), trigger); } }),
          }, text);
          evidenceCfg.set(trigger, { citation: c });
          (inline ? target : footer).append(trigger);
        });
      }
      for (const marker of root.querySelectorAll(".cr-cite")) marker.hidden = !pdfBusy && Number(marker.dataset.stepCitation) > step;
    }

    // ---------- evidence ----------
    // The panel a slide's CracktroDeck.evidence(cfg) button opens (see helpers). While it is open the slide holds:
    // no tick, its CSS animations paused, and on close its clock skips the time held, so tick(t) continues from the
    // exact step. Native modal dialog: the rest of the page is inert; Tab wraps inside; Esc or Close dismisses it.
    // A linked presenter or audience window opens and closes the same panel (evd message, see ---------- presenter ----------).
    // A flow node's tooltip ({ title, text }) opens the same panel with just its title (in the bar, beside Close) and
    // explanation (.evd-tip);
    // either kind is headed by a copy of the node (evdNode).
    // It slides up over a fading backdrop and, closed by Esc, Close, the backdrop or a peer, slides back down (evdHide).
    const evd = h("dialog", { class: "evd", "aria-labelledby": "evd-t" });
    const EVD_OUT = chromeClass("evd-out"),
      EVD_TIP = chromeClass("evd-tip"),
      EVD_TN = chromeClass("evd-tn"),
      EVD_NODE = chromeClass("evd-node");
    let evdTrigger = null,
      evdAt = 0,
      evdSlide = -1,
      evdOutT = 0,
      evdPeer = false; // closed on a peer's message: not sent back, focus stays put
    const evdOpen = () => evd.open;
    document.body.append(evd);
    /** @param {boolean} [now] close at once, without the slide-down (navigation, reading mode, reduced motion) */
    function evdHide(now = false) {
      if (!evd.open) return;
      if (now || reducedMotion()) {
        clearTimeout(evdOutT);
        evd.classList.remove(EVD_OUT);
        return evd.close();
      }
      if (evd.classList.contains(EVD_OUT)) return;
      evd.classList.add(EVD_OUT);
      evdOutT = setTimeout(() => evdHide(true), 300);
    }
    // a slide's evidence triggers in document order: evidence buttons and aw nodes drawn with `tooltip` or `evidence`
    const evbs = n => [...slides[n].el.querySelectorAll(".cr-evb, [data-aw-tooltip], .cr-cite")];
    const evbCfg = b => {
      const tip = AW_TOOLTIP.get(b.getAttribute("data-aw-tooltip") || "");
      return evidenceCfg.get(b) || tip?.ev || tip;
    };
    evidenceShow = (cfg, trigger) => {
      if (lobby || evd.open) return;
      const peer = peerView;
      for (const d of [fz, smp, shr]) if (d.open) d.close();
      // a peer's panel leaves this audience window's kiosk view as it is
      if (kiosk && !peer) setKiosk(false);
      const close = h("button", { class: "fz-x", type: "button", "aria-keyshortcuts": "Escape", title: "Close (Esc)", onclick: () => evdHide() }, "Close · Esc");
      const tip = typeof cfg.text === "string" || cfg.math != null || cfg.steps != null || !!cfg.citation;
      evd.classList.toggle(EVD_TIP, tip);
      if (tip) {
        // formulas are evaluated now, so a function of live state shows the values at the moment the panel opens
        let eqs = null;
        if (cfg.steps != null) {
          try {
            eqs = explainStepNodes(cfg.steps);
          } catch (e) {
            console.warn(e);
            eqs = h("p", { class: "evd-note" }, `Could not render the explanation: ${/** @type {Error} */ (e).message}`);
          }
        } else if (cfg.math != null) {
          try {
            eqs = h("div", { class: "evd-math" }, mathLines(cfg.math).map(l => math(l, { display: true })));
          } catch (e) {
            console.warn(e);
            eqs = h("p", { class: "evd-note" }, `Could not render the math: ${/** @type {Error} */ (e).message}`);
          }
        }
        if (cfg.citation) {
          eqs = sourceEntry(cfg.citation);
          eqs.append(sourceUse(cfg.citation));
        }
        evd.setAttribute("aria-describedby", "evd-d");
        evd.replaceChildren(
          h(
            "div",
            { class: "evd-b" },
            h("div", { class: "evd-bar" }, h("h2", { class: "evd-t", id: "evd-t" }, cfg.citation ? `Reference · ${cfg.citation.ref}` : cfg.title), close),
            h("div", { class: "evd-d", id: "evd-d", tabIndex: 0, role: "region", "aria-label": cfg.citation ? "Citation" : "Explanation" }, eqs, typeof cfg.text === "string" && cfg.steps == null ? h("p", { class: "evd-note" }, evidenceText(cfg.text)) : null)
          )
        );
      } else {
        evd.removeAttribute("aria-describedby");
        evdEvidence(cfg, close);
      }
      const node = trigger?.hasAttribute?.("data-aw-tooltip") ? evdNode(trigger, cfg.title) : null;
      if (node) {
        const t = /** @type {HTMLElement} */ (evd.querySelector("#evd-t"));
        t.classList.add(EVD_TN);
        t.replaceChildren(...node);
      }
      evdTrigger = trigger;
      // a flow node stays lit (halo on) while its panel is open, here and in a linked window
      if (trigger?.hasAttribute?.("data-aw-tooltip")) trigger.classList.add("awi-on");
      evdSlide = cur;
      evdAt = performance.now();
      document.body.classList.add("evd-hold");
      clearTimeout(evdOutT);
      evd.classList.remove(EVD_OUT);
      evd.showModal();
      close.focus({ preventScroll: true });
      const i = linked && !peer && cur >= 0 ? evbs(cur).indexOf(trigger) : -1;
      if (i >= 0) post({ t: "evd", n: cur, i });
    };
    // A flow node's panel is headed by the node itself: a copy of its disc or box (and label pill), fitted to its
    // drawn bounds without the halo. When its label is the title the copy stands in for the text (role=img, named
    // by the title); otherwise the title follows it. Null when the node has no box to copy (not rendered).
    /** @param {Element} node @param {string} title @returns {Node[] | null} */
    function evdNode(node, title) {
      let x0 = Infinity,
        y0 = Infinity,
        x1 = -Infinity,
        y1 = -Infinity;
      const inv = /** @type {SVGGraphicsElement} */ (node).getCTM()?.inverse();
      for (const c of /** @type {SVGGraphicsElement[]} */ ([...node.children])) {
        if (c.matches(".fm-halo, clipPath, title, desc")) continue;
        const b = c.getBBox?.(),
          m = inv && c.getCTM() ? inv.multiply(/** @type {DOMMatrix} */ (c.getCTM())) : new DOMMatrix();
        if (!b || !(b.width || b.height)) continue;
        // getBBox ignores the child's own transform (an icon's translate/scale): map its corners into the node's space
        for (const [x, y] of [[b.x, b.y], [b.x + b.width, b.y], [b.x, b.y + b.height], [b.x + b.width, b.y + b.height]]) {
          const q = new DOMPoint(x, y).matrixTransform(m);
          x0 = Math.min(x0, q.x);
          y0 = Math.min(y0, q.y);
          x1 = Math.max(x1, q.x);
          y1 = Math.max(y1, q.y);
        }
      }
      if (!(x1 > x0 && y1 > y0)) return null;
      const copy = /** @type {Element} */ (node.cloneNode(true));
      copy.querySelectorAll(".fm-halo, clipPath").forEach(e => e.remove());
      for (const a of ["id", "data-aw-tooltip", "tabindex", "role", "aria-haspopup", "aria-label"]) copy.removeAttribute(a);
      copy.classList.remove("fm-tooltip", "fm-evidence", "awi-on", "on");
      const pad = 12,
        w = x1 - x0 + 2 * pad,
        ht = y1 - y0 + 2 * pad,
        label = copy.querySelector(".fm-pill text")?.textContent?.trim() || "",
        same = label.toLowerCase() === title.trim().toLowerCase(),
        svg = awSvg({ cls: EVD_NODE, viewBox: `${x0 - pad} ${y0 - pad} ${w} ${ht}`, label: same ? title : undefined });
      svg.style.width = `${(2.6 * w) / ht}em`;
      if (!same) svg.setAttribute("aria-hidden", "true");
      svg.append(copy);
      return same ? [svg] : [svg, h("span", {}, title)];
    }
    // fills the panel with an evidence config's excerpt, note and source link (and its generating workflow)
    function evdEvidence(cfg, close) {
      const { kind, title, file, lines, first, mark = [], note, href, outcome, source } = cfg;
      const span = (a, b) => (a === b ? `line ${a}` : `lines ${a}–${b}`),
        last = first + lines.length - 1,
        range = span(first, last),
        item = EVIDENCE_ITEM[kind],
        num = item?.[0].exec(href)?.[1];
      // numbered excerpt lines; marked lines become <mark>; md renders a generated item's body as light Markdown
      const excerpt = (ls, l0, marks, label, md) =>
        h(
          "pre",
          { class: md ? "evd-code evd-md" : "evd-code", tabIndex: 0, "aria-label": `${label}, ${span(l0, l0 + ls.length - 1)}${marks.length ? `; highlighted: ${marks.join(", ")}` : ""}` },
          // code lines may carry ANSI SGR colours an agent wrote (see ansi); SGR state flows from line to line
          ((runs) => ls.map((text, i) => {
            const n = l0 + i,
              on = marks.includes(n);
            return h(on ? "mark" : "span", { class: "evd-l", "data-line": n }, h("span", { class: "evd-n" }, String(n)), h("span", { class: "evd-m", "aria-hidden": "true" }, on ? "▶" : ""), md ? evdMd(ansiStrip(text)) : runs[i]?.length ? h("span", {}, ansiRuns(runs[i])) : " ");
          }))(md ? [] : ansiParse(ls))
        );
      const pinLink = (src, l0, l1) => {
        const pin = EVIDENCE_PIN.exec(src);
        return h("a", { class: "evd-src", href: src, target: "_blank", rel: "noopener noreferrer" }, pin ? `View ${span(l0, l1)} at commit ${pin[1].slice(0, 7)} ↗` : "View the source ↗");
      };
      const srcLast = source ? source.first + source.lines.length - 1 : 0;
      evd.replaceChildren(
        h(
          "div",
          { class: "evd-b" },
          h("div", { class: "evd-bar" }, h("p", { class: "evd-k" }, `Evidence · ${EVIDENCE_KINDS[kind]}`), close),
          h("h2", { class: "evd-t", id: "evd-t" }, title),
          file || outcome ? h("p", { class: "evd-f" }, outcome ? h("span", { class: "evd-o" }, `✓ ${outcome}`) : null, file ? `${file} · ${range}` : null) : null,
          excerpt(lines, first, mark, EVIDENCE_KINDS[kind], !!item),
          note ? h("p", { class: "evd-note" }, note) : null,
          item
            ? h("a", { class: "evd-src", href, target: "_blank", rel: "noopener noreferrer" }, `Open ${item[1]} #${num} ↗`)
            : pinLink(href, first, last),
          source
            ? h(
                "section",
                { class: "evd-gen", "aria-label": "Generated by" },
                h("p", { class: "evd-f" }, `Generated by · ${source.file ? `${source.file} · ` : ""}${span(source.first, srcLast)}`),
                excerpt(source.lines, source.first, source.mark || [], EVIDENCE_KINDS[source.kind] || "Workflow source", false),
                source.note ? h("p", { class: "evd-note" }, source.note) : null,
                pinLink(source.href, source.first, srcLast)
              )
            : null
        )
      );
    }
    // a peer opened slide n's i-th evidence panel (i >= 0) or closed its panel (i < 0)
    function evdPeerMsg(n, i) {
      if (!Number.isInteger(i) || i < 0) {
        if (evd.open) evdPeer = true;
        return evdHide();
      }
      const b = n === cur && !redT ? evbs(n)[i] : null,
        cfg = b && evbCfg(b);
      if (cfg) evidenceShow(cfg, b);
    }
    function evdDrop() {
      if (!evd.open) return;
      evdPeer = true;
      evdHide(true);
    }
    evd.addEventListener("keydown", e => {
      if (e.key !== "Tab") return;
      const f = [...evd.querySelectorAll("button, a[href], textarea:not([hidden]), [tabindex='0']")];
      const i = f.indexOf(/** @type {any} */ document.activeElement),
        to = e.shiftKey ? (i <= 0 ? f.length - 1 : i - 1) : i === f.length - 1 ? 0 : i + 1;
      e.preventDefault();
      f[to]?.focus();
    });
    // a click on the backdrop (outside the panel box) closes it too
    evd.addEventListener("click", e => e.target === evd && evdHide());
    // Esc slides it down too (a second Esc while it does closes at once)
    evd.addEventListener("cancel", e => {
      if (evd.classList.contains(EVD_OUT)) return;
      e.preventDefault();
      evdHide();
    });
    evd.addEventListener("close", () => {
      clearTimeout(evdOutT);
      evd.classList.remove(EVD_OUT);
      if (evdSlide === cur) clockOff += performance.now() - evdAt;
      document.body.classList.remove("evd-hold");
      const t = evdTrigger;
      evdTrigger = null;
      // a flow node's panel closed by this window plays the UI blip back
      if (t?.classList.contains("awi-on") && !evdPeer) sfx.ui?.("off");
      t?.classList.remove("awi-on");
      if (evdPeer) evdPeer = false;
      else {
        post({ t: "evd", n: evdSlide, i: -1 });
        t?.focus({ preventScroll: true });
      }
    });
    for (const t of ["touchstart", "touchend"]) evd.addEventListener(t, e => e.stopPropagation(), { passive: true });

    // ---------- accessibility settings ----------
    const motionState = h("span", { class: "ct-a11y-state", "aria-hidden": "true" });
    const disableAnimations = h("button", {
      type: "button", "aria-keyshortcuts": "Q", title: "Disable animations (Q)", onclick: () => setMotion(motionOff),
    }, "Disable animations", motionState);
    const paintMotionButton = () => {
      disableAnimations.setAttribute("aria-pressed", String(motionOff));
      motionState.textContent = motionOff ? "On" : "Off";
    };
    paintMotionButton();
    motionSubs.add(paintMotionButton);
    const visionSelect = h("select", {
      id: "cracktro-color-vision-select", "aria-describedby": "cracktro-color-vision-help",
      onchange: e => setColorVision(e.target.value),
    }, ...[
      ["off", "Off (original colors)"],
      ["protan", "Protan (red deficiency)"],
      ["deutan", "Deutan (green deficiency)"],
      ["tritan", "Tritan (blue deficiency)"],
    ].map(([value, title]) => h("option", { value }, title)));
    const visionHelp = h("p", { id: "cracktro-color-vision-help" });
    const paintVisionControl = () => {
      visionSelect.value = colorVision;
      visionSelect.disabled = SCHEME === "light" || SKINS[skin]?.scheme === "light";
      visionHelp.textContent = visionSelect.disabled ? "Color-vision themes require a dark deck and a skin that does not force light mode." :
        "Derived from the dark colors. Selecting a family uses dark mode; authored light bands, images and slide-drawn canvases are unchanged.";
    };
    paintVisionControl();
    const accessibility = h(
      "dialog",
      { class: "ct-a11y", id: "cracktro-a11y", "aria-labelledby": "cracktro-a11y-heading" },
      h("h2", { id: "cracktro-a11y-heading" }, "Accessibility settings"),
      h("button", {
        type: "button", autofocus: true, title: "Open low vision reading view (Enter or Space)",
        onclick: () => setDisplayMode("reading", true, true),
      }, "Low vision reading view"),
      disableAnimations,
      h("label", { for: visionSelect.id }, "Dark color-vision theme"),
      visionSelect,
      visionHelp,
      h("button", { type: "button", "aria-keyshortcuts": "Escape", title: "Close (Esc)", onclick: () => accessibility.close() }, "Close")
    );
    accessibility.addEventListener("keydown", e => {
      if (!e.ctrlKey && !e.metaKey && !e.altKey && e.key.toLowerCase() === "q" && !e.repeat) {
        e.preventDefault();
        setMotion(motionOff);
      }
    });
    if (accessibilityLauncher) document.body.append(accessibility);

    // ---------- slide map ----------
    // G (or the dock's map button) opens a full-screen overview: per band a header (title and slide range) above a grid of tiles,
    // one per slide, the current one ringed. Tiles fade in staggered by band and position (skipped under prefers-reduced-motion).
    // Click or Enter opens a slide; Left/Right step in slide order, Up/Down move to the nearest tile on the line above/below.
    // A column (a pattern slide with `kids`) gets its own grid line: the pattern tile, then its examples behind a dotted rule.
    const smpBody = h("div", { class: "smp-body" });
    const smpHead = h("h2", { id: "smp-heading", class: "smp-h" }, "Slide map");
    // Tours (very bottom of the map): every slide, each config.tours entry, the custom view in use, and "Design a view".
    // Design mode turns tiles into toggles and band headings into whole-band checkboxes; the bar below the map shows
    // the count, an optional title and the shareable link (?slide=<first slide>&view=<base64url { t, b, s }>).
    let smpDesign = false;
    const smpSel = new Set();
    const bandIdx = b => slides.flatMap((s, i) => (s.band === b ? [i] : []));
    const smpTourList = h("div", { class: "smp-tl", role: "group", "aria-label": "Tours" });
    const smpTours = h(
      "section",
      { class: "smp-row smp-tours", "--c": "#4493f8", "aria-labelledby": "smp-tours-h" },
      h("h3", { class: "smp-l", id: "smp-tours-h" }, "Tours", " ", h("small", {}, "filtered views of the deck, shareable by link")),
      smpTourList
    );
    // Break timer (below the tours): one button per length starts the countdown; the remembered length is pressed.
    const smpTimerList = h("div", { class: "smp-tl", role: "group", "aria-label": "Break timer lengths" });
    const smpTimer = h(
      "section",
      { class: "smp-row smp-tmr", "--c": "#4493f8", "aria-labelledby": "smp-tmr-h" },
      h("h3", { class: "smp-l", id: "smp-tmr-h" }, "Break timer", " ", h("small", {}, "a ZoomIt-style countdown over the deck (Ctrl+3)")),
      smpTimerList
    );
    // Keyboard manual (below the tours): a game-style controls screen, a full keyboard plus one card per group of
    // shortcuts. Each entry is [keys, action]; a key is a string whose "+" joins a chord ("Shift+Home").
    /** @type {Array<[string[], string]>} */
    const SOUND_KEYS = config.sound ? [[["M"], "Sound on or off"]] : [];
    /** @type {[string[], string][]} */
    const SKIN_KEYS = SKIN_NAMES.length > 1 ? [[["T", "Shift+T"], `Theme: next or previous look (${SKIN_NAMES.map(n => SKINS[n].title || n).join(", ")})`]] : [];
    /** @type {Array<[string[], string]>} */
    const WIZARD_KEYS = wizard ? [[["W"], `${wizard.title || "Wizard"}: choose your own workflow`]] : [];
    /** @type {Array<[string[], string]>} */
    const PRESENTER_KEYS = PRESENTER ? [[["H", "Shift+H"], "Presenter view: pause or resume the elapsed time, or reset it"]] : [];
    /** @type {Array<[string, Array<[string[], string]>]>} */
    const KEYMAP = [
      [
        "Move",
        [
          [["Alt+←", "Alt+→", "⌘+←", "⌘+→"], "Previous or next slide, skipping in-slide steps"],
          [["→", "Space", "Enter"], "Next step in the slide, then next slide"],
          [["←", "Backspace"], "Previous step in the slide, then previous slide"],
          [["↑", "↓"], "Up or down a column; past it, ↓ opens the next band at its start and ↑ keeps your place in the line"],
          [["Shift+↑", "Shift+↓", "PgUp", "PgDn"], "Previous band (same place) or start of the next band"],
          [["U"], "Back to the pattern of an example"],
        ],
      ],
      [
        "Jump",
        [
          [["Shift+Home"], "First slide of the band"],
          [["Home", "End"], "First or last slide"],
          [["1…9+Enter"], "Slide by number"],
          [["/", "Ctrl+K", "⌘+K"], "Search slides"],
          [["G"], "Slide map (this screen)"],
          [["B"], "Back to the tour after a jump out of it, at the same slide and step"],
          ...WIZARD_KEYS,
        ],
      ],
      [
        "Show",
        [
          [["N"], "Speaker notes"],
          [["F"], "Fullscreen"],
          [["K"], "Kiosk: auto-advance (Esc stops)"],
          [["C"], "Closed captioning (CC) in kiosk mode"],
          [["V"], "Voice: read captions aloud in kiosk mode"],
          [["P"], "Presenter view: notes, next slide and timer in a second window (kiosk mode)"],
          ...PRESENTER_KEYS,
          ...SOUND_KEYS,
          ...SKIN_KEYS,
          [["Q"], "Animations on or off (also a link's motion=0)"],
          [["S"], "Share a link: kiosk, sound, tour, CC, voice"],
          [["X"], "Leave the tour or view, or forget the way back to it"],
          [["Esc"], "Close notes or dialogs"],
        ],
      ],
      [
        "Draw",
        [
          [["Ctrl+2"], "Draw mode on or off (or the dock's arrow and box tools)"],
          [["Ctrl+Shift"], "Hold and drag: an arrow, head where you press, tail where you let go"],
          [["Ctrl"], "Hold and drag: a box"],
          [["R", "G", "B", "O", "Y", "P"], "In draw mode: red, green, blue, orange, yellow or pink"],
          [["E"], "In draw mode: erase the slide's drawings"],
          [["Ctrl+Z", "⌘+Z"], "In draw mode: undo the last shape"],
          [["Ctrl+1"], "Zoom on or off: magnify around the pointer, which pans the view; click to fix it and draw; leaving erases the drawings (or the dock's zoom tool)"],
          [["+", "-"], "While zoomed: zoom in or out (or the wheel)"],
          [["Esc"], "Leave zoom (erasing its drawings); again, clear the slide's drawings and leave draw mode"],
        ],
      ],
      [
        "Break timer",
        [
          [["Ctrl+3"], "Break timer on or off (or pick a length in the slide map)"],
          [["↑", "↓"], "In the timer: a minute more or less (also → ←, or the wheel)"],
          [["Space"], "In the timer: pause or resume"],
          [["R"], "In the timer: restart"],
          [["T"], "In the timer: ticking sound on or off"],
          [["Esc"], "Close the timer"],
        ],
      ],
      [
        "Slide map",
        [
          [["←", "→"], "In the map: previous or next tile, in slide order"],
          [["↑", "↓"], "In the map: tile on the line above or below"],
          [["Home", "End"], "First or last tile"],
          [["Enter"], "Open the slide"],
          [["T"], "Tours"],
          [["B"], "Break timer lengths"],
          [["D"], "Design a view"],
          [["Esc", "G"], "Close the map"],
        ],
      ],
      [
        "Design a view",
        [
          [["A"], "Select every slide"],
          [["C"], "Clear the selection"],
          [["L"], "Copy the link"],
          [["Ctrl+Enter"], "Apply the view"],
          [["Esc"], "Leave design mode"],
        ],
      ],
    ];
    const keycap = k =>
      h(
        "span",
        { class: "smp-kc" },
        k.split(/(?<=.)\+(?=.)/).flatMap((p, i) => (i ? [h("i", {}, "+"), h("kbd", {}, p)] : [h("kbd", {}, p)]))
      );
    // Full 102-key ISO keyboard (main block, F row, navigation cluster, numpad) drawn in SVG. Keys bound in KEYMAP light
    // up with a short tag; arcs join each chord's modifier to its key ("1…9+Enter" is a dashed sequence). Each key is
    // [label, x, y, w?, h?, k?] in key units; k names the KEYMAP key it stands for (default: the label).
    const KB = (() => {
      /** @type {any[][]} */
      const keys = [["Esc", 0, 0]];
      for (let i = 0; i < 12; i++) keys.push([`F${i + 1}`, 2 + i + Math.floor(i / 4) * 0.5, 0]);
      ["PrtSc", "ScrLk", "Pause"].forEach((l, i) => keys.push([l, 15.5 + i, 0]));
      const row = (y, x, labels) => labels.forEach(l => (Array.isArray(l) ? (keys.push([l[0], x, y, ...l.slice(1)]), (x += l[1] || 1)) : (keys.push([l, x, y]), x++)));
      row(1.5, 0, ["`", ..."123456789".split("").map(d => [d, 1, 1, "1…9"]), "0", "-", "=", ["Backspace", 2]]);
      row(2.5, 0, [["Tab", 1.5], ..."QWERTYUIOP[]"]);
      row(3.5, 0, [["Caps", 1.75], ..."ASDFGHJKL;'#"]);
      row(4.5, 0, [["Shift", 1.25], "\\", ..."ZXCVBNM,./", ["Shift", 2.75]]);
      [
        ["Ctrl", 0, 1.5],
        ["Alt", 2.5, 1.5],
        ["Space", 4, 7],
        ["AltGr", 11, 1.5],
        ["Ctrl", 13.5, 1.5],
      ].forEach(([l, x, w]) => keys.push([l, x, 5.5, w]));
      keys.push(["Enter", 13.5, 2.5, 1.5, 2, "Enter", "iso"]);
      ["Ins", "Home", "PgUp"].forEach((l, i) => keys.push([l, 15.5 + i, 1.5]));
      ["Del", "End", "PgDn"].forEach((l, i) => keys.push([l, 15.5 + i, 2.5]));
      keys.push(["↑", 16.5, 4.5]);
      ["←", "↓", "→"].forEach((l, i) => keys.push([l, 15.5 + i, 5.5]));
      ["Num", "/", "*", "-"].forEach((l, i) => keys.push([l, 19 + i, 1.5]));
      [
        ["7", "8", "9"],
        ["4", "5", "6"],
        ["1", "2", "3"],
      ].forEach((r, j) => r.forEach((d, i) => keys.push([d, 19 + i, 2.5 + j, 1, 1, "1…9"])));
      keys.push(["+", 22, 2.5, 1, 2], ["Enter", 22, 4.5, 1, 2], ["0", 19, 5.5, 2], [".", 21, 5.5]);
      return keys.map(([label, x, y, w = 1, hh = 1, k = label, shape]) => ({ label, x, y, w, h: hh, k, shape }));
    })();
    const KEYTAG = {
      "→": "step",
      "←": "back",
      "↑": "up",
      "↓": "down",
      Space: "step",
      Enter: "step",
      Backspace: "back",
      PgUp: "band",
      PgDn: "band",
      Home: "first",
      End: "last",
      U: "pattern",
      G: "map",
      W: "wizard",
      "/": "search",
      N: "notes",
      F: "full",
      K: "kiosk",
      C: "CC",
      V: "voice",
      M: "sound",
      Q: "motion",
      X: "leave",
      S: "share",
      Esc: "close",
      T: "tours",
      D: "design",
      A: "all",
      L: "link",
      E: "erase",
      Z: "undo",
      "+": "zoom",
      "-": "zoom",
      R: "red",
      B: "resume",
      O: "orange",
      Y: "yellow",
      P: "pink",
      H: "clock",
      Shift: "mod",
      Ctrl: "mod ⌘",
      Alt: "mod ⌘",
      "1…9": "jump",
    };
    // ⌘ sits on Ctrl for ⌘+K and on Alt for ⌘+←/→ (Alt+←/→ is the Windows and Linux slide shortcut)
    const KALIAS = { "⌘": "Ctrl" },
      CALIAS = { "⌘+←": "Alt+←", "⌘+→": "Alt+→" };
    const chord = k => (CALIAS[k] || k).split(/(?<=.)\+(?=.)/).map(p => KALIAS[p] || p);
    const smpKeyboard = (() => {
      const U = 40,
        NS = "http://www.w3.org/2000/svg";
      const s = (tag, attrs = {}, ...kids) => {
        const el = document.createElementNS(NS, tag);
        for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, k === "class" ? chromeClasses(v) : v);
        el.append(...kids.flat(Infinity).filter(k => k != null));
        return el;
      };
      const rows = KEYMAP.flatMap(([, r]) => r);
      const bound = new Set(rows.flatMap(([keys]) => keys.flatMap(chord)));
      const pts = key => {
        const [x, y, w, hh, i] = [key.x * U, key.y * U, key.w * U, key.h * U, 3];
        // ISO Enter: 1.5u wide on its top row, 1.25u on the row below
        return key.shape === "iso"
          ? [
              [x + i, y + i],
              [x + w - i, y + i],
              [x + w - i, y + hh - i],
              [x + 0.25 * U + i, y + hh - i],
              [x + 0.25 * U + i, y + U - i],
              [x + i, y + U - i],
            ]
          : [
              [x + i, y + i],
              [x + w - i, y + i],
              [x + w - i, y + hh - i],
              [x + i, y + hh - i],
            ];
      };
      const centre = key => [(key.x + (key.shape ? 0.75 : key.w / 2)) * U, (key.y + (key.shape ? 0.5 : key.h / 2)) * U];
      const anchor = key => [centre(key)[0], key.y * U + 5];
      // a chord joins the nearest pair of its keys outside the numpad (right Shift to the arrows, 9 to Enter) so arcs stay short
      const nearest = (a, b) => {
        /** @type {[number, any, any] | undefined} */
        let best;
        // a digit chord (Ctrl+2) finds its key by label: digit keys stand for "1…9"
        const at = c => KB.filter(key => (key.k === c || key.label === c) && key.x < 19);
        for (const p of at(a))
          for (const q of at(b)) {
            const d = Math.hypot(p.x - q.x, p.y - q.y);
            if (!best || d < best[0]) best = [d, p, q];
          }
        return best.slice(1);
      };
      const combos = new Map();
      for (const [keys, act] of rows)
        for (const key of keys) {
          const parts = chord(key);
          if (parts.length < 2) continue;
          const id = parts.join("+");
          if (!combos.has(id)) combos.set(id, { parts, acts: [], seq: parts[0] === "1…9" });
          if (!combos.get(id).acts.includes(act)) combos.get(id).acts.push(act);
        }
      const arcs = [...combos.values()].map(c => {
        const [[x1, y1], [x2, y2]] = nearest(c.parts[0], c.parts[1]).map(anchor);
        const lift = 0.6 * U + Math.abs(x2 - x1) * 0.3;
        return s(
          "g",
          { class: `kb-arc${c.seq ? " seq" : ""}`, "data-parts": c.parts.join(" ") },
          s("path", { d: `M${x1} ${y1} Q${(x1 + x2) / 2} ${Math.min(y1, y2) - lift} ${x2} ${y2}` }),
          s("circle", { cx: x1, cy: y1, r: 4 }),
          s("circle", { cx: x2, cy: y2, r: 4 })
        );
      });
      const keyEls = KB.map(key => {
        const p = pts(key),
          [cx, cy] = centre(key),
          on = bound.has(key.k),
          tag = on && KEYTAG[key.k];
        const poly = dy => p.map(([x, y]) => `${x},${y + dy}`).join(" ");
        return s(
          "g",
          { class: `kb-k${on ? " on" : ""}${key.k === "Shift" || key.k === "Ctrl" || key.k === "Alt" ? " mod" : ""}`, "data-k": key.k },
          s("polygon", { class: "kb-sk", points: poly(0) }),
          s("polygon", { class: "kb-top", points: poly(-3) }),
          s("text", { x: cx, y: cy - (tag ? 6 : 2), class: "kb-l" }, key.label),
          tag ? s("text", { x: cx, y: cy + 9, class: "kb-t" }, tag) : null
        );
      });
      const svg = s(
        "svg",
        { viewBox: `-8 -12 ${23 * U + 16} ${6.5 * U + 20}`, role: "img", "aria-label": "Full keyboard: lit keys have shortcuts, arcs join a modifier or digits to their key; the cards below list every shortcut" },
        s("g", {}, keyEls),
        s("g", { class: "kb-arcs" }, arcs)
      );
      const HINT = "Point at a key or an arc to see what it does";
      const cap = h("p", { class: "smp-kcap" }, HINT);
      const actsFor = k => rows.filter(([keys]) => keys.some(key => chord(key).includes(k))).map(([keys, act]) => `${keys.filter(key => chord(key).includes(k)).join(", ")}: ${act}`);
      const light = (keys, arcSel, text) => {
        svg.querySelectorAll(".hot").forEach(el => el.classList.remove("hot"));
        keys.forEach(k => svg.querySelectorAll(`.cr-kb-k[data-k="${CSS.escape(k)}"]`).forEach(el => el.classList.add("hot")));
        arcSel.forEach(el => el.classList.add("hot"));
        cap.textContent = text;
      };
      svg.addEventListener("pointerover", e => {
        const arc = e.target.closest(".cr-kb-arc"),
          key = e.target.closest(".cr-kb-k.on");
        if (arc) {
          const parts = arc.dataset.parts.split(" ");
          light(parts, [arc], `${parts.join(arc.classList.contains("seq") ? " then " : "+")}: ${combos.get(parts.join("+")).acts.join(" · ")}`);
        } else if (key) {
          const k = key.dataset.k,
            linked = [...svg.querySelectorAll(".cr-kb-arc")].filter(a => a.dataset.parts.split(" ").includes(k));
          light([k, ...linked.flatMap(a => a.dataset.parts.split(" "))], linked, actsFor(k).join(" · "));
        } else light([], [], HINT);
      });
      svg.addEventListener("pointerleave", () => light([], [], HINT));
      return h("div", { class: "smp-kbd" }, h("div", { class: "smp-kbw" }, svg), cap);
    })();
    // Touch gestures: a phone shows the deck letterboxed and loops each gesture with its action on screen; pointing at
    // (or tapping) a row plays only that gesture. Rows mirror the window touch handlers (see navigation).
    const GESTURES = [
      ["Swipe ←", "Next slide", "Next", "ph-l", [[220, 98]], "M220 98H80"],
      ["Swipe →", "Previous slide", "Previous", "ph-r", [[80, 98]], "M80 98H220"],
      ["Swipe ↑", "Down the column, else next band", "Down", "ph-u", [[214, 128]], "M214 128V40"],
      ["Swipe ↓", "Up the column, else previous band", "Up", "ph-d", [[214, 40]], "M214 40V128"],
      ["Tap", "Next step, or jump on a tile", "Step / jump", "ph-tap", [[126, 120]], ""],
      ["Pinch in", "Zoom out to the slide map", "Slide map", "", [[66, 36]], "M66 36L100 58M234 124L200 102"],
    ];
    const smpGestures = (() => {
      const NS = "http://www.w3.org/2000/svg";
      const s = (tag, attrs = {}, ...kids) => {
        const el = document.createElementNS(NS, tag);
        for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, k === "class" ? chromeClasses(v) : v);
        el.append(...kids.flat(Infinity).filter(k => k != null));
        return el;
      };
      const groups = GESTURES.map(([, , label, anim, [[x, y]], trail], i) => {
        const f = (cx, cy, name, cls = "ph-f") => s("circle", { class: cls, cx, cy, r: 11, style: `--i:${i};animation-name:${name}` });
        const fingers = i === 5 ? [f(66, 36, "ph-p1"), f(234, 124, "ph-p2")] : anim === "ph-tap" ? [s("circle", { class: "ph-ring", cx: x, cy: y, r: 11, style: `--i:${i}` }), f(x, y, "ph-tap", "ph-f ph-tapf")] : [f(x, y, anim)];
        return s("g", { class: "ph-g", "data-i": i, style: `--i:${i}` }, s("text", { class: "ph-lb", x: 150, y: 76 }, label), trail ? s("path", { class: "ph-tr", d: trail }) : null, fingers);
      });
      const svg = s(
        "svg",
        { viewBox: "0 0 300 160", role: "img", "aria-label": "Phone showing the touch gestures: swipes move through slides and bands, a tap reveals the next step or jumps on a tile, a pinch in opens the slide map" },
        s("rect", { class: "ph-body", x: 4, y: 10, width: 292, height: 140, rx: 24 }),
        s("rect", { class: "ph-scr", x: 16, y: 18, width: 268, height: 124, rx: 14 }),
        s("rect", { class: "ph-body", x: 22, y: 62, width: 8, height: 36, rx: 4 }),
        s("rect", { class: "ph-sl", x: 52, y: 25, width: 196, height: 110, rx: 4 }),
        s("rect", { class: "ph-tl", x: 62, y: 36, width: 80, height: 9, rx: 2 }),
        s("rect", { class: "ph-tl", x: 62, y: 50, width: 50, height: 5, rx: 2, opacity: 0.5 }),
        [60, 106, 152, 198].map(x => s("rect", { class: "ph-tile", x, y: 112, width: 40, height: 16, rx: 2 })),
        [0, 1, 2, 3, 4].map(i => s("rect", { class: "ph-dock", x: 262, y: 48 + i * 13, width: 10, height: 10, rx: 2 })),
        groups
      );
      const card = h("div", { class: "smp-ph" });
      const rows = GESTURES.map(([g, act], i) => h("div", { "data-i": i }, h("dt", {}, g), h("dd", {}, act)));
      const solo = i => {
        card.classList.toggle("solo", i != null);
        groups.forEach((g, j) => g.classList.toggle("on", j === i));
        rows.forEach((r, j) => r.classList.toggle("on", j === i));
      };
      const dl = h("dl", {}, rows);
      dl.addEventListener("pointerover", e => {
        const r = e.target.closest("[data-i]");
        if (r) solo(+r.dataset.i);
      });
      dl.addEventListener("pointerleave", () => solo(null));
      card.append(svg, dl);
      return card;
    })();
    const smpKeys = h(
      "section",
      { class: "smp-row smp-keys", "--c": "#4493f8", "aria-labelledby": "smp-keys-h" },
      h("h3", { class: "smp-l", id: "smp-keys-h" }, "Keyboard and touch", " ", h("small", {}, "every shortcut and touch gesture")),
      h(
        "div",
        { class: "smp-kg" },
        smpKeyboard,
        smpGestures,
        KEYMAP.map(([title, rows]) =>
          h(
            "div",
            { class: "smp-kb" },
            h("h4", {}, title),
            h(
              "dl",
              {},
              rows.map(([keys, act]) => h("div", {}, h("dt", {}, keys.map(keycap)), h("dd", {}, act)))
            )
          )
        )
      )
    );
    const smpCount = h("span", { class: "smp-dc", "aria-live": "polite" });
    const smpTitle = h("input", { type: "text", class: "smp-dt", placeholder: "View title (optional)", maxLength: 80, "aria-label": "View title", oninput: () => smpPaint() });
    const smpLink = h("input", { type: "text", class: "smp-dl", readOnly: true, "aria-label": "Link to this view", onfocus: e => e.target.select() });
    const dbtn = (text, key, label, fn, cls = "") => h("button", { class: `smp-db ${cls}`, type: "button", title: `${text} (${label})`, "aria-keyshortcuts": key, onclick: fn }, text);
    const smpApply = dbtn("Apply view", "Control+Enter", "Ctrl+Enter", () => smpUse(viewFrom({ view: b64e(smpSpec()) }), false), "go");
    const smpCopy = dbtn("Copy link", "L", "L", () => {
      const done = () => ((smpCopy.textContent = "Copied"), setTimeout(() => (smpCopy.textContent = "Copy link"), 1500));
      navigator.clipboard?.writeText(smpLink.value).then(done, () => smpLink.select()) ?? smpLink.select();
    });
    const smpDBar = h(
      "div",
      { class: "smp-d", role: "group", "aria-label": "Design a view" },
      smpCount,
      dbtn("Select all", "A", "A", () =>
        smpPick(
          slides.map((s, i) => i),
          true
        )
      ),
      dbtn("Clear", "C", "C", () => smpPick([...smpSel], false)),
      smpTitle,
      smpLink,
      smpCopy,
      smpApply,
      dbtn("Cancel", "Escape", "Esc", () => smpDesignMode(false))
    );
    // the designed view: whole bands by group (later slides of the band join automatically), other slides by id
    const smpSpec = () => {
      const b = [],
        s = [];
      rows.forEach((r, bi) => {
        const idx = bandIdx(bi);
        if (idx.every(i => smpSel.has(i))) b.push(r.group);
        else for (const i of idx) if (smpSel.has(i)) s.push(slides[i].id);
      });
      const t = smpTitle.value.trim();
      return { ...(t && { t }), ...(b.length && { b }), ...(s.length && { s }) };
    };
    const smpPick = (idx, on) => {
      for (const i of idx) on ? smpSel.add(i) : smpSel.delete(i);
      // an example rides with its pattern: it cannot be picked alone and leaves with it
      for (const i of smpSel) if (pat(i) >= 0 && !smpSel.has(pat(i))) smpSel.delete(i);
      smpPaint();
    };
    function smpDesignMode(on) {
      smpDesign = on;
      if (on) {
        smpSel.clear();
        for (const i of view ? view.order : []) smpSel.add(i);
        smpTitle.value = view && !view.tour && view.title !== "Custom view" ? view.title : "";
      }
      smp.classList.toggle("design", on);
      smpHead.textContent = on ? "Design a view: pick slides or whole bands" : "Slide map";
      smpPaint();
      if (on) smpTiles[cur]?.focus({ preventScroll: true });
    }
    // start (or, with null, leave) a view from the map; a new tour opens its first slide
    function smpUse(v, restart = true) {
      smp.close();
      setView(v);
      go(!restart && vis(cur) ? cur : firstVis());
    }
    const smpTourBtn = (text, sub, pressed, fn) =>
      h("button", { class: "smp-tb", type: "button", "aria-pressed": String(pressed), title: `${text}: ${sub} (T to reach the tours, Tab, Enter)`, onclick: fn }, h("b", {}, text), h("span", {}, sub));
    function smpPaint() {
      smpTiles.forEach((t, i) => {
        t.classList.toggle("out", !smpDesign && !vis(i));
        const off = smpDesign && pat(i) >= 0 && !smpSel.has(pat(i));
        t.classList.toggle("off", off);
        if (off) t.setAttribute("aria-disabled", "true");
        else t.removeAttribute("aria-disabled");
        if (smpDesign) t.setAttribute("aria-pressed", String(smpSel.has(i)));
        else t.removeAttribute("aria-pressed");
      });
      smpBody.querySelectorAll(".cr-smp-bx").forEach((x, b) => {
        const idx = bandIdx(b),
          k = idx.filter(i => smpSel.has(i)).length;
        x.checked = k === idx.length;
        x.indeterminate = k > 0 && k < idx.length;
      });
      const count = n => `${n} slide${n === 1 ? "" : "s"}`;
      smpTourList.replaceChildren(
        ...[
          smpTourBtn("All slides", count(slides.length), !view, () => smpUse(null, false)),
          ...Object.entries(TOURS).map(([name, t]) => {
            const set = resolveView(t);
            return set && smpTourBtn(t.title || name, t.summary ? `${count(set.size)} · ${t.summary}` : count(set.size), view?.tour === name, () => smpUse(viewFrom({ tour: name })));
          }),
          view && !view.tour ? smpTourBtn(view.title, `${count(view.set.size)} · custom view`, true, () => smpUse(view, false)) : null,
          h(
            "button",
            { class: "smp-tb design", type: "button", "aria-pressed": String(smpDesign), "aria-keyshortcuts": "D", title: "Design a view: pick slides or bands, share the link (D)", onclick: () => smpDesignMode(!smpDesign) },
            h("b", {}, "Design a view"),
            h("span", {}, "pick slides or bands, share the link")
          ),
        ].filter(Boolean)
      );
      smpTimerList.replaceChildren(
        ...[...new Set([...TMR_PRESETS, tmrMin])]
          .sort((a, b) => a - b)
          .map(m =>
            h(
              "button",
              { class: "smp-tb", type: "button", "aria-pressed": String(m === tmrMin), title: `Start a ${m}-minute break timer (B to reach the timer, Tab, Enter)`, onclick: () => openTimer(m) },
              h("b", {}, `${m} min`),
              h("span", {}, `back at ${tmrWall(Date.now() + m * TMR_MIN)}`)
            )
          )
      );
      if (!smpDesign) return;
      const spec = smpSpec(),
        first = slides.findIndex((s, i) => smpSel.has(i));
      smpCount.textContent = `${smpSel.size} of ${count(slides.length)}`;
      smpLink.value = smpSel.size ? deepLink([`slide=${encodeURIComponent(slides[first].id)}`, `view=${b64e(spec)}`]) : "";
      smpApply.disabled = smpCopy.disabled = !smpSel.size;
    }
    // Light/Dark mode switch for scheme "auto" decks (the break timer has its own dock button): it names the mode it
    // switches to; a skin that forces a mode disables it.
    const smpScheme = SCHEME === "auto" ? h("button", { class: "fz-x smp-scheme", type: "button", onclick: () => setScheme(MODE === "light" ? "dark" : "light") }) : null;
    const paintScheme = () => {
      paintVisionControl();
      if (!smpScheme) return;
      const forced = SKINS[skin]?.scheme;
      smpScheme.textContent = MODE === "light" ? "Dark mode" : "Light mode";
      smpScheme.disabled = !!forced || colorVision !== "off";
      smpScheme.title = forced ? `This skin is always ${forced}` : colorVision !== "off" ? "Turn off the color-vision theme in Accessibility settings to use light mode" :
        MODE === "light" ? "Switch to dark mode" : "Switch to light mode";
    };
    paintScheme();
    onRestyle = paintScheme;
    const smp = h(
      "dialog",
      { class: "smp", "aria-labelledby": smpHead.id, "data-organize": "" },
      h(
        "div",
        { class: "smp-bar" },
        smpHead,
        // which Cracktro runtime this deck runs: the stamped release tag, or "unversioned" (never guessed from HEAD)
        RELEASE
          ? h("a", { class: "smp-ver", href: `https://github.com/${RELEASE.repo}/releases/tag/${RELEASE.tag}`, target: "_blank", rel: "noopener", title: `Cracktro ${RELEASE.tag} release notes` }, `cracktro ${RELEASE.tag}`)
          : h("span", { class: "smp-ver", title: "An unversioned Cracktro runtime: a source checkout or a copy without a release stamp" }, "cracktro unversioned"),
        accessibilityLauncher ? h("button", {
          class: "smp-a11y", type: "button", "aria-haspopup": "dialog", "aria-controls": accessibility.id,
          title: "Open accessibility settings (Enter or Space)", onclick: () => accessibility.showModal(),
        }, "Accessibility") : null,
        smpScheme,
        h("button", { class: "fz-x", type: "button", "aria-label": "Close slide map (Esc)", "aria-keyshortcuts": "Escape G", title: "Close slide map (Esc or G)", onclick: () => smp.close() }, "Esc")
      ),
      smpBody,
      smpDBar
    );
    document.body.append(smp);
    let smpTiles = null,
      smpSkin = null; // the skin the tiles were coloured with; a later open rebuilds them after a switch
    const smpBuild = () => {
      smpTiles = [];
      smpSkin = skin;
      smpBody.replaceChildren(
        ...rows.map((r, b) => {
          const c = THEME[r.group].accent[0],
            band = slides.filter(s => s.band === slides[r.start].band),
            first = slides.indexOf(band[0]) + 1,
            last = slides.indexOf(band[band.length - 1]) + 1,
            all = band.map(s => {
              const n = slides.indexOf(s),
                works = new Set(citations(n).map(c => c.ref)).size,
                destination = `Go to slide ${n + 1}: ${label(s) || rowName(r.group)}${works ? `, ${works} reference${works === 1 ? "" : "s"}` : ""}`,
                t = h(
                  "button",
                  {
                    class: `smp-t${s.header ? " hd" : s.parent ? " sub" : ""}`,
                    type: "button",
                    "aria-label": destination,
                    title: `${destination} (arrows to move, Enter)`,
                    onclick: () => (smpDesign ? smpPick([n], !smpSel.has(n)) : (smp.close(), go(n))),
                  },
                  h("b", {}, String(n + 1).padStart(2, "0"), s.kids ? h("i", { title: `${s.kids.length} examples below` }, `↓${s.kids.length}`) : null),
                  h("span", {}, label(s) || rowName(r.group), works ? ` [${works}]` : "")
                );
              smpTiles[n] = t;
              return t;
            });
          // a column (pattern + its examples) takes its own grid line, the examples after the pattern tile
          const tiles = all.flatMap(t => {
            const s = slides[smpTiles.indexOf(t)];
            if (s.parent) return [];
            if (!s.kids) return [t];
            return [
              h(
                "div",
                { class: "smp-col", "data-n": s.kids.length + 1 },
                t,
                h(
                  "div",
                  { class: "smp-kids", role: "group", "aria-label": `${label(s)} examples` },
                  s.kids.map(k => smpTiles[slides.indexOf(k)])
                )
              ),
            ];
          });
          const id = `smp-b${b}`;
          return h(
            "section",
            { class: "smp-row", "--c": c, "aria-labelledby": id },
            h(
              "h3",
              { class: "smp-l", id, "data-n": r.start },
              h("input", {
                type: "checkbox",
                class: "smp-bx",
                "aria-label": `Include the whole ${rowName(r.group)} band`,
                onchange: e => smpPick(bandIdx(b), e.target.checked),
              }),
              rowName(r.group),
              " ",
              h("small", {}, first === last ? `#${first}` : `#${first}–${last}`)
            ),
            h("div", { class: "smp-tiles" }, tiles)
          );
        }),
        smpTours,
        smpTimer,
        smpKeys
      );
    };
    // nearest tile on the next visual line above or below (tiles wrap, so bands can span several lines)
    const smpVert = (from, down) => {
      const a = from.getBoundingClientRect(),
        cx = a.left + a.width / 2,
        cy = a.top + a.height / 2;
      let best = null,
        bd = Infinity;
      for (const t of smpTiles) {
        const b = t.getBoundingClientRect(),
          dy = b.top + b.height / 2 - cy;
        if (down ? dy <= 4 : dy >= -4) continue;
        const d = Math.abs(dy) * 100 + Math.abs(b.left + b.width / 2 - cx);
        if (d < bd) ((bd = d), (best = t));
      }
      return best;
    };
    // a column spans its pattern plus examples, capped at the grid's track count, so short columns share a line with other tiles
    const smpFit = () => {
      const grid = smpBody.querySelector(".cr-smp-tiles");
      if (!grid || !smp.open) return;
      const cols = getComputedStyle(grid).gridTemplateColumns.split(" ").length;
      for (const c of smpBody.querySelectorAll(".cr-smp-col")) c.style.setProperty("--gc", `span ${Math.min(cols, +c.dataset.n)}`);
    };
    new ResizeObserver(smpFit).observe(smpBody);
    // staggered entrance rippling out from the current slide, capped so far tiles do not lag
    const smpDelay = n => `${Math.min(600, Math.abs(n - cur) * 18)}ms`;
    function openMap() {
      if (smp.open) return;
      if (fz.open) fz.close();
      if (!smpTiles || smpSkin !== skin) smpBuild();
      if (smpDesign) smpDesignMode(false);
      smpTiles.forEach((t, i) => {
        t.classList.toggle("on", i === cur);
        if (i === cur) t.setAttribute("aria-current", "true");
        else t.removeAttribute("aria-current");
        t.style.setProperty("--d", smpDelay(i));
      });
      // band headers enter with their first tile; a column's dotted rule with its first example
      for (const l of smpBody.querySelectorAll(".cr-smp-l[data-n]")) l.style.setProperty("--d", smpDelay(+l.dataset.n));
      for (const k of smpBody.querySelectorAll(".cr-smp-kids")) k.style.setProperty("--d", k.firstChild.style.getPropertyValue("--d"));
      smpPaint();
      smp.showModal();
      smpFit();
      const t = smpTiles[cur];
      t?.focus({ preventScroll: true });
      t?.scrollIntoView({ block: "center" });
    }
    smp.addEventListener("keydown", e => {
      /** @type {any} */
      const target = e.target;
      if (!e.ctrlKey && !e.metaKey && !e.altKey && e.key.toLowerCase() === "q" && !e.repeat && (!target.matches?.("input") || target.type === "checkbox")) {
        e.preventDefault();
        setMotion(motionOff);
        return;
      }
      // typing a view title, or toggling a band checkbox, keeps its own keys
      if (target.matches?.("input") && e.key !== "Escape" && !(target.type === "checkbox" && e.key.startsWith("Arrow"))) return;
      // settle the entrance so Up/Down measure final tile positions (finish() throws on the manual's looping gestures)
      for (const a of smp.getAnimations?.({ subtree: true }) || []) if (a.effect?.getComputedTiming().endTime !== Infinity) a.finish();
      const i = smpTiles.indexOf(document.activeElement);
      let to = null;
      if (e.key === "ArrowRight" || e.key === "ArrowLeft") to = smpTiles[Math.min(slides.length - 1, Math.max(0, (i < 0 ? cur : i) + (e.key === "ArrowRight" ? 1 : -1)))];
      else if (e.key === "ArrowDown" || e.key === "ArrowUp") to = smpVert(smpTiles[i < 0 ? cur : i], e.key === "ArrowDown");
      else if (e.key === "Home") to = smpTiles[0];
      else if (e.key === "End") to = smpTiles[slides.length - 1];
      else if (e.key === "Escape" && smpDesign) {
        e.preventDefault();
        smpDesignMode(false);
        return;
      } else if (/^[tdaclbTDACLB]$/.test(e.key) || (e.key === "Enter" && (e.ctrlKey || e.metaKey))) {
        // map shortcuts: T tours, B break timer, D design mode; in design mode A select all, C clear, L copy link, Ctrl+Enter apply
        const k = e.key.toLowerCase(),
          list = { t: smpTourList, b: smpTimerList }[k];
        const btn = list
          ? list.querySelector('[aria-pressed="true"]') || list.firstElementChild
          : k === "d"
            ? smpTourList.querySelector(".design")
            : smpDesign && { a: smpDBar.children[1], c: smpDBar.children[2], l: smpCopy, enter: smpApply }[k];
        if (!btn) return;
        e.preventDefault();
        if (list) (btn.focus({ preventScroll: true }), btn.scrollIntoView({ block: "nearest" }));
        else if (!btn.disabled) btn.click();
        return;
      } else if (e.key === "Escape" || e.key === "g" || e.key === "G") {
        e.preventDefault();
        smp.close();
        return;
      } else return;
      e.preventDefault();
      if (to) (to.focus({ preventScroll: true }), to.scrollIntoView({ block: "nearest" }));
    });
    smp.addEventListener("click", e => e.target === smp && smp.close());
    smp.addEventListener("close", () => {
      if (smp.open) return; // a queued close event can arrive after the map reopens
      if (smpDesign) smpDesignMode(false);
      /** @type {any} */
      const active = document.activeElement;
      if (!tmr.open && !readingMode && active !== smBtn) active?.blur?.(); // keep focus when handing it to another view
    });
    for (const t of ["touchstart", "touchend"]) smp.addEventListener(t, e => e.stopPropagation(), { passive: true });

    // ---------- share ----------
    // S (or the dock's share button) opens a dialog that builds a deep link: the current slide, a tour or the current
    // view, and launch options as hash parameters (&kiosk=1, &sound=1|0, &cc=1|0, &voice=1|0). Opening the link
    // applies them once (see launch below); a kiosk link first shows the lobby, whose Start click is the user
    // gesture browsers require for sound, fullscreen and speech. The Link | Embed | PDF | Video switch at the top turns
    // the dialog into iframe code for the current slide alone (see embedCode), a PDF of the chosen slides (see
    // pdfExport) or a recording of them playing (see vidExport).
    const shrOpt = (text, sub) => {
      const input = h("input", { type: "checkbox", onchange: () => shrPaint() }),
        small = h("small", {}, sub);
      return { input, small, el: h("label", { class: "shr-o" }, input, h("span", {}, text, small)) };
    };
    const shrHere = shrOpt("Start at this slide", ""),
      shrKiosk = shrOpt("Kiosk", "Lobby, then fullscreen auto-advance"),
      shrSound = shrOpt("Sound", "Band music and effects"),
      shrCc = shrOpt("Captions (CC)", "Kiosk news captions"),
      shrVoice = shrOpt("Voice", VOICE ? "Captions read aloud" : "Not supported in this browser"),
      shrSkin = shrOpt("Theme", ""),
      // the Video tab's own soundtrack and captions; the voice is the recorded track (REC): tab capture hears an audio
      // element, not the system speech engine speechSynthesis talks through
      vidSound = shrOpt("Sound", "Band music and effects"),
      vidCc = shrOpt("Captions (CC)", "Burned into the picture"),
      vidVoice = shrOpt("Voice", REC ? "The recorded voice track" : "Needs the recorded voice track"),
      vidMic = shrOpt("Microphone", "Your live narration, mixed in");
    // a video plays the talk as presented: sound and the recorded voice start on, captions off; choices then persist
    vidSound.input.checked = true;
    vidVoice.input.checked = REC;
    // the microphone starts off; ticking it asks for permission once, which is also what reveals device names
    const MIC_OK = !!navigator.mediaDevices?.getUserMedia,
      MIC_KEY = storeKey("aw-mic");
    vidMic.input.addEventListener("change", () => vidMic.input.checked && micList(true));
    if (MIC_OK) navigator.mediaDevices.addEventListener?.("devicechange", () => vidMic.input.checked && micList(false));
    const shrMode = v => h("input", { type: "radio", name: "shr-mode", value: v, onchange: () => shrPaint() }),
      shrAsLink = shrMode("link"),
      shrAsEmbed = shrMode("embed"),
      shrAsPdf = shrMode("pdf"),
      shrAsVideo = shrMode("video"),
      shrSeg = h(
        "div",
        { class: "shr-seg", role: "radiogroup", "aria-label": "Share as" },
        h("label", {}, shrAsLink, "Link"),
        h("label", {}, shrAsEmbed, "Embed"),
        h("label", {}, shrAsPdf, "PDF"),
        h("label", {}, shrAsVideo, "Video")
      );
    const shrTour = h("select", { class: "shr-sel", id: "shr-tour", onchange: () => (pdfOff.clear(), shrPaint()) });
    const shrLink = h("input", { type: "text", class: "shr-in", readOnly: true, "aria-label": "Link to share", onfocus: e => e.target.select() });
    const shrCopyBtn = (field, text) => {
      const b = h(
        "button",
        {
          class: "shr-db go",
          type: "button",
          onclick: () => {
            const done = () => ((b.textContent = "Copied"), setTimeout(() => (b.textContent = text), 1500));
            navigator.clipboard?.writeText(field.value).then(done, () => field.select()) ?? field.select();
          },
        },
        text
      );
      return b;
    };
    const shrCopy = shrCopyBtn(shrLink, "Copy link");
    // Embed: iframe code for the current slide alone (?slide=<id>&skin=<name>&embed=1), e.g. as an illustration in a blog post.
    // It always names the skin: without it the frame would fall back to the reader's own saved pick.
    // The sandbox keeps the frame from navigating its host page or opening windows; the slide runs no navigation itself.
    const shrEmbed = h("textarea", { class: "shr-in shr-code", id: "shr-embed", readOnly: true, rows: 3, spellcheck: false, onfocus: e => e.target.select() });
    const shrEmbedCopy = shrCopyBtn(shrEmbed, "Copy embed code");
    const embedSrc = n => `${location.href.split(/[?#]/)[0]}?slide=${encodeURIComponent(slides[n].id)}${skin ? `&skin=${encodeURIComponent(skin)}` : ""}&embed=1`;
    const shrEsc = s => String(s).replace(/&/g, "&amp;").replace(/"/g, "&quot;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
    const embedCode = n => {
      const src = embedSrc(n),
        title = [label(slides[n]), document.title].filter(Boolean).join(" · ");
      return `<iframe src="${shrEsc(src)}" title="${shrEsc(title)}" width="960" height="540" style="width:100%;height:auto;aspect-ratio:16/9;border:0" loading="lazy" sandbox="allow-scripts allow-same-origin"></iframe>`;
    };
    // Try it applies the link in place: the hash routes the slide and tour, then the launch options run
    const shrTry = h(
      "button",
      {
        class: "shr-db",
        type: "button",
        onclick: () => {
          const url = shrLink.value;
          shr.close();
          history.replaceState(null, "", url);
          followHash();
        },
      },
      "Try it"
    );
    // Share… hands the link to the system share sheet (Web Share API) where the browser has one
    const SHARE_OK = typeof navigator.share === "function";
    const shrNative = h(
      "button",
      {
        class: "shr-db",
        type: "button",
        hidden: !SHARE_OK,
        onclick: () => {
          const url = shrLink.value;
          navigator
            .share({ title: document.title, url })
            .catch(e => e?.name !== "AbortError" && shrLink.select());
        },
      },
      "Share…"
    );
    // Preview opens the embedded slide in a new tab: trying it in place would leave this page without navigation
    const shrPreview = h("button", { class: "shr-db", type: "button", onclick: () => window.open(embedSrc(cur), "_blank", "noopener") }, "Preview");
    const shrHead = h("h2", { class: "shr-h", id: "shr-h" }, "Share a link"),
      shrSlides = h("label", { class: "shr-tl", for: "shr-tour" }, "Slides", shrTour),
      shrLinkRow = h("div", { class: "shr-l" }, shrLink, shrCopy, shrNative, shrTry),
      shrSlide = h("b", {}),
      shrLinkOpts = h("div", { class: "shr-g" }, shrHere.el, shrKiosk.el, ...(config.sound ? [shrSound.el] : []), shrCc.el, shrVoice.el, ...(SKIN_NAMES.length > 1 ? [shrSkin.el] : [])),
      shrEmbedNote = h("p", { class: "shr-tl shr-note" }, shrSlide, h("span", {}, "plays its steps on its own: silent, no navigation")),
      shrEmbedRow = h("div", { class: "shr-l" }, shrEmbed, shrEmbedCopy, shrPreview),
      // the PDF and video slide choice: a collapsed summary that opens into a check box per slide, grouped by band;
      // the filter narrows the list and All/None act on the slides it shows; Current ticks the current slide alone
      shrPickN = h("span", { class: "shr-pk-n" }),
      shrPickFind = h("input", {
        class: "shr-in shr-pk-f",
        type: "search",
        autocomplete: "off",
        spellcheck: "false",
        placeholder: "Filter slides",
        "aria-label": "Filter slides",
        oninput: () => pdfFilter(),
      }),
      shrPickAll = h("button", { class: "shr-db", type: "button", onclick: () => pdfSet(true) }, "All"),
      shrPickNone = h("button", { class: "shr-db", type: "button", onclick: () => pdfSet(false) }, "None"),
      shrPickCur = h("button", { class: "shr-db", type: "button", title: "Tick only the current slide", onclick: () => pdfOnlyCurrent() }, "Current"),
      shrPickList = h("div", { class: "shr-pk-l", role: "group", "aria-label": "Slides to include" }),
      shrPickNil = h("p", { class: "shr-pk-e", hidden: true }, "No slide matches the filter."),
      shrPagesRow = h(
        "details",
        { class: "shr-pk", id: "shr-pick" },
        h("summary", {}, "Slides", shrPickN),
        h("div", { class: "shr-pk-b" }, h("div", { class: "shr-l" }, shrPickFind, shrPickAll, shrPickNone, shrPickCur), shrPickNil, shrPickList)
      ),
      shrStep = h(
        "select",
        {
          class: "shr-sel shr-step",
          id: "shr-step",
          onchange: () => {
            vidStepS = +shrStep.value || 2.5;
            shrPaint();
          },
        },
        ...[1.5, 2.5, 4, 6].map(s => h("option", { value: String(s) }, `${s} s per step`))
      ),
      shrStepRow = h("label", { class: "shr-tl", for: "shr-step" }, "Pace", shrStep),
      shrVidOpts = h("div", { class: "shr-g" }, ...(config.sound ? [vidSound.el] : []), vidCc.el, vidVoice.el, ...(MIC_OK ? [vidMic.el] : [])),
      shrMic = h(
        "select",
        { class: "shr-sel", id: "shr-mic", onchange: () => { try { localStorage.setItem(MIC_KEY, shrMic.value); } catch {} } },
        h("option", { value: "" }, "Default microphone")
      ),
      shrMicRow = h("label", { class: "shr-tl", for: "shr-mic" }, "Mic", shrMic),
      shrPdfCount = h("b", {}),
      shrPdfWhat = h("span", {}),
      shrPdfNote = h("p", { class: "shr-tl shr-note" }, shrPdfCount, shrPdfWhat),
      shrPdfBtn = h("button", { class: "shr-db go", type: "button", onclick: () => pdfExport() }, "Download PDF"),
      shrVidBtn = h("button", { class: "shr-db go", type: "button", onclick: () => vidExport() }, "Record video"),
      shrPdfBar = h("i", {}),
      shrPdfProg = h("div", { class: "shr-pdf-p", role: "progressbar", "aria-label": "PDF progress", "aria-valuemin": "0", "aria-valuemax": "100", "aria-valuenow": "0", hidden: true }, shrPdfBar),
      shrPdfMsg = h("p", { class: "shr-pdf-s", role: "status", "aria-live": "polite" }),
      shrPdfRow = h("div", { class: "shr-l" }, shrPdfBtn, shrVidBtn),
      // a finished recording waits here: play it, then save it where you choose, share it or discard it
      shrVidPlay = h("video", { class: "shr-vid", controls: true, playsInline: true, preload: "metadata", "aria-label": "The recorded video" }),
      shrVidSave = h("button", { class: "shr-db go", type: "button", onclick: () => vidSave() }, "Save video…"),
      shrVidShare = h("button", { class: "shr-db", type: "button", hidden: true, onclick: () => vidShare() }, "Share…"),
      shrVidDrop = h("button", { class: "shr-db", type: "button", onclick: () => vidDrop() }, "Discard"),
      shrVidOut = h("div", { class: "shr-vo", hidden: true }, shrVidPlay, h("div", { class: "shr-l" }, shrVidSave, shrVidShare, shrVidDrop));
    // deck indices left out of a PDF or video (ticked = included); the slide choice or a fresh dialog brings them all back
    const pdfOff = new Set();
    let pdfKey = "";
    /** @type {{ n: number, box: HTMLInputElement, row: HTMLElement, text: string }[]} */
    let pdfItems = [];
    /** @typedef {{ key: number, box: HTMLInputElement, row: HTMLElement, grid: HTMLElement, name: string, items: typeof pdfItems }} PdfBand */
    /** @type {PdfBand[]} */
    let pdfBands = [];
    const shr = h(
      "dialog",
      { class: "shr", "aria-labelledby": "shr-h" },
      h(
        "div",
        { class: "shr-b" },
        h("div", { class: "shr-bar" }, shrHead, h("button", { class: "fz-x", type: "button", "aria-label": "Close (Esc)", title: "Close (Esc)", onclick: () => shr.close() }, "Esc")),
        shrSeg,
        shrSlides,
        shrLinkOpts,
        shrLinkRow,
        shrEmbedNote,
        shrEmbedRow,
        shrPagesRow,
        shrStepRow,
        shrVidOpts,
        shrMicRow,
        shrPdfNote,
        shrPdfRow,
        shrPdfProg,
        shrPdfMsg,
        shrVidOut
      )
    );
    document.body.append(shr);
    shr.addEventListener("click", e => e.target === shr && shr.close());
    for (const t of ["touchstart", "touchend"]) shr.addEventListener(t, e => e.stopPropagation(), { passive: true });
    function shrPaint() {
      // an embed is the current slide alone, silent, without kiosk mode: the link options do not apply; a PDF or a
      // video keeps only the slide choice (and a video its pace)
      const e = shrAsEmbed.checked,
        pdf = shrAsPdf.checked,
        vid = shrAsVideo.checked,
        out = pdf || vid,
        k = shrKiosk.input.checked;
      shrHead.textContent = e ? "Embed a slide" : pdf ? "Download a PDF" : vid ? "Record a video" : "Share a link";
      shrSlides.hidden = e;
      shrLinkOpts.hidden = shrLinkRow.hidden = e || out;
      shrEmbedNote.hidden = shrEmbedRow.hidden = !e;
      shrPagesRow.hidden = shrPdfNote.hidden = shrPdfRow.hidden = shrPdfMsg.hidden = !out;
      shrStepRow.hidden = shrVidOpts.hidden = shrVidBtn.hidden = !vid;
      vidVoice.input.disabled = !REC;
      shrMicRow.hidden = !vid || !vidMic.input.checked;
      shrPdfBtn.hidden = !pdf;
      shrPdfProg.hidden = !pdf || !pdfRun;
      shrVidOut.hidden = !vid || !vidOut || !!vidRun;
      // a result or error line belongs to the tab that wrote it
      const mode = pdf ? "pdf" : vid ? "video" : "";
      if (mode && shrPdfMsg.dataset.mode !== mode && !pdfRun && !vidRun) pdfSay("");
      if (mode) shrPdfMsg.dataset.mode = mode;
      if (out) {
        const n = pdfSlides().length,
          { order, err } = pdfPick();
        pdfList();
        shrPickCur.disabled = !pdfSlides().includes(cur);
        shrPickN.textContent = order?.length === n ? `All ${n}` : `${order?.length || 0} of ${n}`;
        shrPdfCount.textContent = err ? `${n} slide${n === 1 ? "" : "s"}` : `${order.length < n ? `${order.length} of ` : ""}${n} slide${n === 1 ? "" : "s"}`;
        shrPdfWhat.textContent = vid
          ? `play their steps in real time, ${vidLength(order || [])}, recorded from this tab by the browser: share this tab when it asks`
          : order?.some(i => citations(i).length || isBibliography(i))
          ? "each at its last step, with references on additional pages as needed"
          : "each at its last step, rendered in this browser into one file that fits a LinkedIn document post";
        shrPagesRow.setAttribute("aria-invalid", String(!!err));
        if (!pdfRun && !vidRun) {
          const why = err || (vid && !VIDEO_OK ? "This browser cannot record a tab: try Chrome, Edge or Firefox." : "");
          shrPdfBtn.disabled = shrVidBtn.disabled = !!why;
          // a slide-choice error owns the status line only while it stands: a valid choice clears it, not a result
          if (why) pdfSay(why, true);
          else if (shrPdfMsg.dataset.pages) pdfSay("");
          shrPdfMsg.dataset.pages = why ? "1" : "";
        }
      }
      shrSlide.textContent = label(slides[cur]);
      shrCc.input.disabled = !k;
      shrVoice.input.disabled = !k || !VOICE;
      const parts = [];
      if (shrHere.input.checked) parts.push(`slide=${encodeURIComponent(slides[cur].id)}`);
      if (shrTour.value) parts.push(shrTour.value);
      if (k) parts.push("kiosk=1");
      if (config.sound) parts.push(`sound=${shrSound.input.checked ? 1 : 0}`);
      if (k) parts.push(`cc=${shrCc.input.checked ? 1 : 0}`);
      if (k && VOICE) parts.push(`voice=${shrVoice.input.checked ? 1 : 0}`);
      if (SKIN_NAMES.length > 1 && shrSkin.input.checked) parts.push(`skin=${encodeURIComponent(skin)}`);
      shrLink.value = deepLink(parts);
      shrEmbed.value = embedCode(cur);
    }
    function openShare() {
      if (shr.open || lobby) return;
      if (fz.open) fz.close();
      if (smp.open) smp.close();
      if (wizOpen()) wizard.close?.();
      const opts = [h("option", { value: "" }, "All slides")];
      if (view && !view.tour) opts.push(h("option", { value: view.key }, `This view: ${view.title}`));
      for (const [name, t] of Object.entries(TOURS)) if (resolveView(t)) opts.push(h("option", { value: `tour=${name}` }, `Tour: ${t.title || name}`));
      shrTour.replaceChildren(...opts);
      shrTour.value = view?.key || "";
      shrHere.input.checked = true;
      shrHere.small.textContent = label(slides[cur]);
      shrKiosk.input.checked = !!kiosk;
      shrSound.input.checked = !sfx.muted;
      shrCc.input.checked = capPref;
      shrVoice.input.checked = !!voicePref;
      shrSkin.small.textContent = SKINS[skin]?.title || skin;
      shrSkin.input.checked = skin !== SKIN_DEFAULT;
      shrAsLink.checked = true;
      pdfOff.clear();
      shrPickFind.value = "";
      pdfFilter();
      shrPagesRow.open = false;
      shrStep.value = String(vidStepS);
      pdfSay("");
      shrPaint();
      shr.showModal();
      shrCopy.focus();
    }

    // ---------- pdf ----------
    // The share dialog's PDF tab renders the chosen slides (all, the current view or a tour, optionally narrowed to
    // the slides ticked in its picker) into one PDF in the
    // browser: pdf.js (window.CracktroPdf, beside runtime.js) also renders WebMCP snapshots and loads on first use.
    // Each PDF slide is shown, stepped to its
    // last step (onNext until it declines, then its still() frame, or else its clock run ahead for timed steps, finite
    // animations finished), then drawn over its background, wash and grid into a 1920x1080 JPEG page with the slide's
    // title as a bookmark.
    // Closing the dialog cancels; the deck returns to the slide it showed, with sound and peers untouched.
    /** @type {{ cancelled: boolean } | null} */
    let pdfRun = null;
    /** @type {Promise<NonNullable<Window["CracktroPdf"]>> | null} */
    let pdfLib = null;
    const loadSlideRenderer = () =>
      (pdfLib ??= new Promise((ok, no) => {
        if (window.CracktroPdf) return ok(window.CracktroPdf);
        dbgPdf("loading pdf.js");
        const s = h("script", { src: new URL("pdf.js", RUNTIME_SRC || location.href).href, async: true });
        s.onload = () => (window.CracktroPdf ? ok(window.CracktroPdf) : no(new Error("pdf.js did not define CracktroPdf")));
        s.onerror = () => no(new Error("could not load pdf.js"));
        document.head.append(s);
      }).catch(e => {
        pdfLib = null;
        throw e;
      }));
    // the slide choice's indices in deck order: "" all, else a tour or view key
    const pdfSlides = () => {
      const v = shrTour.value && viewFrom(Object.fromEntries(new URLSearchParams(shrTour.value)));
      return v ? [...v.set].sort((a, b) => a - b) : slides.map((_, i) => i);
    };
    // the chosen slides still ticked in the picker: the deck indices to render in order, or why there are none
    /** @returns {{ order: number[], err?: undefined } | { order?: undefined, err: string }} */
    function pdfPick() {
      const order = pdfSlides().filter(n => !pdfOff.has(n));
      return order.length ? { order } : { err: "No slide is ticked: choose at least one slide." };
    }
    // the picker's check boxes for the chosen slides, rebuilt when that choice changes: a band's slides sit under a
    // band check box (mixed when only some are ticked); slides outside a band stand alone
    function pdfList() {
      const all = pdfSlides(),
        key = all.join();
      if (key !== pdfKey) {
        pdfKey = key;
        pdfItems = [];
        pdfBands = [];
        const kids = [];
        /** @type {PdfBand | null} */
        let band = null;
        for (const n of all) {
          const s = slides[n],
            text = label(s) || rowName(s.group),
            box = h("input", { type: "checkbox", onchange: () => (box.checked ? pdfOff.delete(n) : pdfOff.add(n), shrPaint()) }),
            row = h("label", { class: `shr-pk-s${s.header ? " hd" : ""}`, title: text }, box, h("span", {}, text)),
            item = { n, box, row, text: text.toLowerCase() };
          pdfItems.push(item);
          if (BANDS[s.group]) {
            if (band?.key !== s.band) {
              const bbox = h("input", { type: "checkbox", "aria-label": `Every slide in ${rowName(s.group)}` }),
                grid = h("div", { class: "shr-pk-g", role: "group", "aria-label": rowName(s.group) });
              const b = (band = {
                key: s.band,
                box: bbox,
                row: h("label", { class: "shr-pk-h", "--c": THEME[s.group].accent[0] }, bbox, rowName(s.group)),
                grid,
                name: rowName(s.group).toLowerCase(),
                items: [],
              });
              bbox.onchange = () => {
                for (const it of b.items) bbox.checked ? pdfOff.delete(it.n) : pdfOff.add(it.n);
                shrPaint();
              };
              grid.append(band.row);
              pdfBands.push(band);
              kids.push(grid);
            }
            band.items.push(item);
            band.grid.append(row);
          } else {
            band = null;
            const last = kids.at(-1);
            if (last?.classList.contains("solo")) last.append(row);
            else kids.push(h("div", { class: "shr-pk-g solo" }, row));
          }
        }
        shrPickList.replaceChildren(...kids);
        pdfFilter();
      }
      for (const it of pdfItems) it.box.checked = !pdfOff.has(it.n);
      for (const b of pdfBands) {
        const on = b.items.filter(it => !pdfOff.has(it.n)).length;
        b.box.checked = on === b.items.length;
        b.box.indeterminate = on > 0 && on < b.items.length;
      }
    }
    // the filter hides slides whose title (or band name) misses it, and bands left empty
    function pdfFilter() {
      const q = shrPickFind.value.trim().toLowerCase();
      let shown = 0;
      for (const it of pdfItems) {
        const band = pdfBands.find(b => b.items.includes(it));
        it.row.hidden = !!q && !it.text.includes(q) && !band?.name.includes(q);
        if (!it.row.hidden) shown++;
      }
      for (const b of pdfBands) b.row.hidden = b.grid.hidden = b.items.every(it => it.row.hidden);
      for (const g of shrPickList.querySelectorAll(".solo")) g.hidden = [...g.children].every(r => r.hidden);
      shrPickNil.hidden = shown > 0;
    }
    // All/None tick or clear the slides the filter shows
    function pdfSet(on) {
      for (const it of pdfItems) if (!it.row.hidden) on ? pdfOff.delete(it.n) : pdfOff.add(it.n);
      shrPaint();
    }
    // Current ticks the slide the deck shows and clears every other one, filtered or not
    function pdfOnlyCurrent() {
      for (const n of pdfSlides()) n === cur ? pdfOff.delete(n) : pdfOff.add(n);
      shrPaint();
      pdfItems.find(it => it.n === cur)?.row.scrollIntoView({ block: "nearest" });
    }
    /** @param {string} text */
    function pdfSay(text, err = false) {
      shrPdfMsg.textContent = text;
      shrPdfMsg.classList.toggle("err", err);
    }
    // a frame, or 50 ms when the tab is hidden and frames stop
    const pdfFrame = () =>
      new Promise(ok => {
        const t = setTimeout(ok, 50);
        requestAnimationFrame(() => (clearTimeout(t), ok(null)));
      });
    const pdfSettle = async el => {
      for (const a of el.getAnimations({ subtree: true }))
        try {
          if (a.effect?.getComputedTiming().endTime !== Infinity && !loopCapped.has(a)) a.finish();
        } catch {}
      await pdfFrame();
    };
    // Brings slide n to the frame a forward viewer ends on: entered from its start, every step taken and timed
    // autoplay run out on an advanced slide clock, a looping or clock-driven slide held at its still(). Says how that
    // frame is known to be final: "still" (the slide drew it), "steps" (no clock-driven drawing remains) or
    // "indeterminate" (a tick() without still(), or steps or autoplay that never ran out).
    /** @returns {Promise<"still" | "steps" | "indeterminate">} */
    async function finishSlide(n) {
      const s = slides[n];
      pdfStill = false;
      show(n, true, 1);
      await pdfFrame();
      let done = false;
      for (let k = 0; k < 120; k++) {
        const r = s.remaining?.() || 0;
        if (Number.isFinite(r) && r > 0) clockOff -= r + 50;
        else if (s.onNext?.()) clockOff -= 4000;
        else {
          done = true;
          break;
        }
        await pdfFrame();
      }
      /** @type {"still" | "steps" | "indeterminate"} */
      let final = done && !s.tick ? "steps" : "indeterminate";
      // a looping slide would wrap past its end: it shows its finished frame itself
      if (s.still) {
        pdfStill = true;
        await s.still();
        if (done) final = "still";
      }
      await pdfFrame();
      await pdfSettle(s.el);
      await pdfSettle(wash);
      await pdfFrame(); // the background repaints with the slide's theme
      return final;
    }
    async function pdfPages(lib, n, out, run) {
      const s = slides[n];
      if ((await finishSlide(n)) === "indeterminate" && !s.still) {
        clockOff -= 60000; // best effort: tick-driven builds run a minute ahead
        await pdfFrame();
        await pdfSettle(s.el);
      }
      return renderPdfPages(lib, s, out, run, isBibliography(n) && s.el.querySelector(".cr-bib-results"));
    }
    async function pdfReferences(lib, order, out, run) {
      const el = h("section", { class: "slide cr-bib-page", "aria-hidden": "true" },
        h("h2", {}, "References"), bibliographyIndex({ selection: new Set(order) }));
      stage.append(el);
      try {
        return await renderPdfPages(lib, { el, group: slides[cur].group }, out, run, el.querySelector(".cr-bib-results"));
      } finally {
        el.remove();
      }
    }
    async function renderPdfPages(lib, s, out, run, list) {
      const pages = [];
      const capture = async () => {
        await paintSlideFrame(lib, s, out);
        pages.push({ jpeg: await lib.jpeg(out, 0.9), width: W, height: H, title: label(s) });
      };
      // The PDF renderer clones computed styles, not scroll offsets. Pack whole works onto each
      // page; an unusually long entry continues on the next page with one line of overlap.
      if (!list?.clientHeight || list.scrollHeight <= list.clientHeight) await capture();
      else {
        const items = [...list.children];
        list.replaceChildren();
        try {
          for (const item of items) {
            if (run.cancelled) break;
            list.append(item);
            if (list.scrollHeight <= list.clientHeight) continue;
            if (list.childElementCount > 1) {
              item.remove();
              await capture();
              list.replaceChildren(item);
            }
            if (item.offsetHeight <= list.clientHeight) continue;
            const stride = Math.max(list.clientHeight / 2, list.clientHeight - parseFloat(getComputedStyle(item).lineHeight));
            for (let offset = 0; !run.cancelled; offset += stride) {
              item.style.transform = `translateY(-${offset}px)`;
              await capture();
              if (offset + list.clientHeight >= item.offsetHeight) break;
            }
            item.remove();
          }
          if (list.childElementCount && !run.cancelled) await capture();
        } finally {
          for (const item of items) item.style.removeProperty("transform");
          list.replaceChildren(...items);
        }
      }
      return pages;
    }
    // controller.capture: one slide's final frame, text and optional image, with the shown slide restored after.
    let capBusy = false;
    /** @type {CracktroDeck.Controller["capture"]} */
    async function captureSlide(id, opts = {}) {
      const { width = W, height = H, image = "image/png", quality = 0.9 } = opts;
      const n = typeof id === "number" ? id : slides.findIndex(s => s.id === id);
      if (!slides[n]) throw new Error(`CracktroDeck: no slide ${typeof id === "number" ? id : `#${id}`}`);
      if (readingMode) throw new Error("CracktroDeck: switch to stage mode to capture a slide");
      if (capBusy || pdfBusy || vidRun) throw new Error("CracktroDeck: finish the current export or capture first");
      capBusy = true;
      const back = cur,
        loud = config.sound && !sfx.muted;
      /** @type {HTMLCanvasElement | null} */
      let out = null;
      try {
        const lib = image ? await loadSlideRenderer() : null;
        if (kiosk) setKiosk(false);
        setInk(null);
        setZoom(false);
        if (loud) applySound(false);
        pdfBusy = true;
        const final = await finishSlide(n),
          s = slides[n];
        /** @type {CracktroDeck.Capture} */
        const res = { id: s.id || "", index: n, final, text: s.el.innerText || "" };
        if (lib && final !== "indeterminate") {
          out = /** @type {HTMLCanvasElement} */ (h("canvas", { width, height }));
          await paintSlideFrame(lib, s, out);
          res.image = out.toDataURL(String(image), quality);
        }
        return res;
      } finally {
        if (out) out.width = out.height = 0;
        pdfStill = false;
        if (pdfBusy) {
          pdfBusy = false;
          restoring = true;
          try {
            if (back >= 0) show(back, true);
          } finally {
            restoring = false;
          }
        }
        if (loud) applySound(true);
        capBusy = false;
      }
    }
    /**
     * @param {NonNullable<Window["CracktroPdf"]>} lib
     * @param {CracktroDeck.Slide} s
     * @param {HTMLCanvasElement} out
     */
    async function paintSlideFrame(lib, s, out) {
      const g = out.getContext("2d");
      if (!g) throw new Error("this browser has no canvas memory left for the slide image");
      g.setTransform(out.width / W, 0, 0, out.height / H, 0, 0);
      const th = THEME[s.group];
      const [r, gr, b] = th.base || [13, 17, 23];
      g.fillStyle = `rgb(${r},${gr},${b})`;
      g.fillRect(0, 0, W, H);
      // the stage's unzoomed box in client px crops the window-sized background canvases
      const bx = fitC[0] - (W * fitS) / 2,
        by = fitC[1] - (H * fitS) / 2,
        crop = (c, k) => g.drawImage(c, bx * k, by * k, W * fitS * k, H * fitS * k, 0, 0, W, H);
      // a drawn picture drops its image at once: WebKit frees decoded pictures lazily, starving later slides' canvases
      const paint = img => {
        g.drawImage(img, 0, 0, W, H);
        img.src = "";
      };
      crop(canvas, canvas.width / innerWidth);
      if (s.red) {
        // the wash fills the window like the background: picture it at that size and crop the stage from it
        const img = await lib.picture(wash, { width: innerWidth, height: innerHeight });
        crop(img, 1);
        img.src = "";
      }
      crop(gridc, gridc.width / innerWidth);
      const skip = el => el.classList?.contains("cr-evb-slot");
      paint(await lib.picture(s.el, { width: W, height: H, skip }));
    }
    // LinkedIn document posts take one page size (every page here is 1920x1080), at most 300 pages and 100 MB
    const LINKEDIN = { pages: 300, bytes: 100 * 1048576 };
    // the file name, without its extension, for the current choice: taken once when a run starts, as the picker stays live
    const pdfStem = () => {
      const v = shrTour.value && viewFrom(Object.fromEntries(new URLSearchParams(shrTour.value))),
        n = pdfSlides().length,
        order = pdfPick().order || [],
        pages = order.length && order.length < n && (order.length === 1 ? label(slides[order[0]]) : `${order.length} of ${n} slides`);
      const base = [document.title || "slides", v?.title, pages].filter(Boolean).join(" - ");
      return (
        base
          .replace(/[\\/:*?"<>|\u0000-\u001f]+/g, " ")
          .replace(/\s+/g, " ")
          .trim()
          .slice(0, 120) || "slides"
      );
    };
    async function pdfExport() {
      const pick = pdfPick();
      if (pdfRun || !pick.order) return;
      const run = (pdfRun = { cancelled: false }),
        order = pick.order,
        name = `${pdfStem()}.pdf`,
        back = cur,
        loud = config.sound && !sfx.muted,
        // one page canvas for the whole run: WebKit frees canvas memory lazily and fails a long deck otherwise
        out = h("canvas", { width: W, height: H });
      const say = pdfSay;
      const bar = f => {
        shrPdfBar.style.width = `${(f * 100).toFixed(1)}%`;
        shrPdfProg.setAttribute("aria-valuenow", String(Math.round(f * 100)));
      };
      shrPdfBtn.disabled = true;
      shrPdfProg.hidden = false;
      bar(0);
      say("Loading the PDF generator…");
      try {
        const lib = await loadSlideRenderer();
        if (kiosk) setKiosk(false);
        setInk(null);
        setZoom(false);
        if (loud) applySound(false);
        pdfBusy = true;
        const pages = [];
        for (const [i, n] of order.entries()) {
          if (run.cancelled) return;
          say(`Rendering slide ${i + 1} of ${order.length}: ${label(slides[n])}`);
          try {
            if (n === autoBibliography && order.some(i => citations(i).length))
              pages.push(...await pdfReferences(lib, order, out, run));
            else pages.push(...await pdfPages(lib, n, out, run));
          } catch (e) {
            if (e instanceof Error && e.name !== "SecurityError") e.message = `${label(slides[n])}: ${e.message}`;
            throw e;
          }
          bar((i + 1) / order.length);
        }
        if (!run.cancelled && order.some(n => citations(n).length) && !order.some(n => isBibliography(n) && slides[n].el.querySelector("[data-bibliography-index]"))) {
          say("Rendering references…");
          pages.push(...await pdfReferences(lib, order, out, run));
        }
        if (run.cancelled) return;
        say("Writing the PDF…");
        const blob = lib.build(pages, { title: document.title || "" }),
          url = URL.createObjectURL(blob),
          a = h("a", { href: url, download: name });
        document.body.append(a);
        a.click();
        a.remove();
        setTimeout(() => URL.revokeObjectURL(url), 60000);
        const big = pages.length > LINKEDIN.pages || blob.size > LINKEDIN.bytes;
        say(
          `Downloaded ${name} (${pages.length} page${pages.length === 1 ? "" : "s"}, ${(blob.size / 1048576).toFixed(1)} MB).` +
            (big ? ` Too large for a LinkedIn document post (at most ${LINKEDIN.pages} pages and 100 MB): choose fewer pages.` : ""),
          big
        );
      } catch (e) {
        console.warn("CracktroDeck: PDF export failed", e);
        say(e?.name === "SecurityError" ? "This browser will not read back rendered slides; try Chrome, Edge or Firefox." : `PDF export failed: ${e?.message || e}`, true);
      } finally {
        out.width = out.height = 0;
        pdfStill = false;
        if (pdfBusy) {
          pdfBusy = false;
          if (back >= 0) show(back, true);
        }
        if (loud) applySound(true);
        shrPdfBtn.disabled = false;
        shrPdfProg.hidden = true;
        if (pdfRun === run) pdfRun = null;
        shrPdfMsg.dataset.pages = "";
        if (shr.open) shrPaint();
      }
    }
    shr.addEventListener("close", () => {
      if (pdfRun) pdfRun.cancelled = true;
      shrVidPlay.pause();
    });

    // ---------- video ----------
    // The share dialog's Video tab records the chosen slides (the same choice and ticked slides as the PDF) playing in
    // real time, transitions, steps and sound included, with the browser's own tab capture: getDisplayMedia asks to
    // share this tab (preferCurrentTab), Region Capture crops it to the stage where supported (Chromium), and
    // MediaRecorder encodes it as WebM (VP9 or VP8, Opus), else MP4 where WebM can't be recorded. No library, server or extension: the
    // file is written in this browser. While recording, the chrome and pointer hide and every key and click is
    // swallowed; Esc or the browser's Stop sharing ends early and still saves what was filmed. Each slide holds for
    // one pace after it enters and after each step, the last one more, and a timed slide (remaining()) first finishes
    // its autoplay; the deck then returns to the slide it showed.
    // Its options pick the soundtrack and captions: Sound (band music and effects), Captions (the kiosk news captions,
    // kept on the stage so the crop films them) and Voice (the recorded voice track, captured as tab audio); with
    // captions or voice a slide also holds until its conversation is over (the voice at most VOICE_HOLD_MS).
    // Microphone adds the presenter's live narration from the input chosen under Mic, mixed with the tab audio.
    const VIDEO_OK = !!(navigator.mediaDevices?.getDisplayMedia && window.MediaRecorder);
    // fills the Mic picker with this machine's audio inputs, keeping the last choice; browsers name devices only after
    // the page may use a microphone, so ask (from the Microphone tick) opens and closes one to get that permission
    async function micList(ask) {
      const md = navigator.mediaDevices;
      let probe = null;
      try {
        const inputs = async () => (await md.enumerateDevices()).filter(d => d.kind === "audioinput");
        let devs = await inputs();
        if (ask && !devs.some(d => d.label)) {
          probe = await md.getUserMedia({ audio: true });
          devs = await inputs();
        }
        let keep = shrMic.value;
        try {
          keep ||= localStorage.getItem(MIC_KEY) || "";
        } catch {}
        shrMic.replaceChildren(
          h("option", { value: "" }, "Default microphone"),
          ...devs.filter(d => d.deviceId && d.deviceId !== "default" && d.deviceId !== "communications").map((d, i) => h("option", { value: d.deviceId }, d.label || `Microphone ${i + 1}`))
        );
        shrMic.value = [...shrMic.options].some(o => o.value === keep) ? keep : "";
      } catch (e) {
        if (!ask) return;
        vidMic.input.checked = false;
        shrPaint();
        pdfSay(
          e?.name === "NotAllowedError" ? "Microphone blocked: allow it in this site's browser settings to narrate the video." : `No microphone available: ${e?.message || e}`,
          true
        );
      } finally {
        for (const t of probe?.getTracks() || []) t.stop();
      }
    }
    let vidStepS = 2.5;
    const VID_IN_MS = 900; // a slide's entrance transition
    // a slide's least airtime after it enters: one pace, or its captions' dwell or recorded voice when they run longer
    const vidHold = (n, cc, voice) => {
      const v = voice && voiceClip(n) ? +(VT.slides[slides[n].id]?.[1] || 0) * 1000 : 0;
      return Math.max(vidStepS * 1000, cc ? capDwell(n) : 0, Math.min(v, VOICE_HOLD_MS));
    };
    const vidLength = order => {
      const cc = vidCc.input.checked,
        voice = vidVoice.input.checked && REC,
        s = Math.round(order.reduce((t, n) => t + VID_IN_MS + vidHold(n, cc, voice), vidStepS * 1000) / 1000);
      return `at least ${s < 90 ? `${s} s` : `${Math.round(s / 60)} min`}`;
    };
    // the first container and codecs this browser records, WebM first; audio only when a type carries it
    const vidType = audio =>
      (audio
        ? ["video/webm;codecs=vp9,opus", "video/webm;codecs=vp8,opus", "video/webm", "video/mp4;codecs=avc1.640028,mp4a.40.2", "video/mp4;codecs=avc1.42E01E,mp4a.40.2"]
        : ["video/webm;codecs=vp9", "video/webm;codecs=vp8", "video/webm", "video/mp4;codecs=avc1.640028", "video/mp4;codecs=avc1.42E01E", "video/mp4"]
      ).find(t => MediaRecorder.isTypeSupported(t)) || "";
    async function vidExport() {
      const pick = pdfPick();
      if (vidRun || pdfRun || !pick.order || !VIDEO_OK) return;
      shrVidPlay.pause();
      vidStepS = +shrStep.value || 2.5;
      const run = (vidRun = /** @type {{ stop: boolean, wake?: () => void }} */ ({ stop: false })),
        order = pick.order,
        back = cur,
        keepView = view,
        keepRet = ret,
        keepTour = shrTour.value,
        keepOff = [...pdfOff],
        stem = pdfStem(),
        title = document.title,
        loud = !!config.sound && !sfx.muted,
        wantSound = !!config.sound && vidSound.input.checked,
        wantCc = vidCc.input.checked,
        wantVoice = vidVoice.input.checked && REC,
        wantMic = MIC_OK && vidMic.input.checked,
        micId = shrMic.value,
        STEP = vidStepS * 1000;
      shrVidBtn.disabled = true;
      pdfSay("Choose this tab in the browser's share prompt…");
      sfx.unlock?.();
      /** @type {MediaStream | null} */
      let stream = null,
        /** @type {MediaStream | null} */
        mic = null,
        /** @type {AudioContext | null} */
        mix = null,
        rec = null,
        note = "",
        failed = false,
        moved = false;
      const swallow = e => {
        if (e.type === "keydown" && e.key === "Escape") vidStop();
        e.preventDefault();
        e.stopImmediatePropagation();
      };
      const BLOCK = ["keydown", "keyup", "pointerdown", "click", "wheel", "touchstart"];
      const wait = ms =>
        new Promise(ok => {
          if (run.stop) return ok(null);
          const t = setTimeout(ok, ms);
          run.wake = () => (clearTimeout(t), ok(null));
        });
      // a staged move takes 1.5 s, longer in a throttled tab: wait for the slide itself, and never film the wrong one
      const reach = async n => {
        const t = performance.now();
        while (!run.stop && (cur !== n || redT)) {
          if (performance.now() - t > 20000) throw Object.assign(new Error(`Recording cancelled: the slide "${label(slides[n])}" did not come up.`), { name: "VidSlide" });
          // a move asked for during another staged move is dropped: ask again once it lands
          if (cur !== n && !redT) go(n);
          await wait(100);
        }
      };
      try {
        // must run first in the click: the share prompt needs its user activation
        stream = await navigator.mediaDevices.getDisplayMedia(
          /** @type {any} */ ({
            video: { displaySurface: "browser", frameRate: { ideal: 30, max: 60 } },
            audio: wantSound || wantVoice ? { suppressLocalAudioPlayback: false } : false,
            preferCurrentTab: true,
            selfBrowserSurface: "include",
            surfaceSwitching: "exclude",
            systemAudio: "exclude",
          })
        );
        const track = /** @type {MediaStreamTrack & { cropTo?: (target: unknown) => Promise<void> }} */ (stream.getVideoTracks()[0]);
        track.addEventListener("ended", vidStop);
        const Crop = /** @type {any} */ (window).CropTarget;
        if (Crop && track.cropTo) {
          try {
            await track.cropTo(await Crop.fromElement(stage));
          } catch {
            throw Object.assign(new Error("Share this tab to record its slides: another tab or window cannot be cropped to the stage."), { name: "VidTab" });
          }
        } else note = " The whole shared surface was filmed: this browser cannot crop it to the stage.";
        // the narrator's microphone joins the tab's audio: a recorder keeps one audio track, so both are mixed into one
        let film = stream;
        if (wantMic) {
          pdfSay("Allow the microphone if the browser asks…");
          try {
            mic = await navigator.mediaDevices.getUserMedia({ audio: { ...(micId ? { deviceId: { exact: micId } } : {}), echoCancellation: true, noiseSuppression: true } });
          } catch (e) {
            throw Object.assign(new Error(`Recording cancelled: ${e?.name === "NotAllowedError" ? "the microphone was not allowed" : e?.name === "OverconstrainedError" || e?.name === "NotFoundError" ? "the chosen microphone is not connected" : `the microphone failed (${e?.message || e})`}.`), { name: "VidMic" });
          }
          const tab = stream.getAudioTracks();
          if (tab.length) {
            mix = new AudioContext();
            const out = mix.createMediaStreamDestination();
            mix.createMediaStreamSource(new MediaStream(tab)).connect(out);
            mix.createMediaStreamSource(mic).connect(out);
            await mix.resume();
            film = new MediaStream([track, ...out.stream.getAudioTracks()]);
          } else film = new MediaStream([track, ...mic.getAudioTracks()]);
        }
        let type = vidType(film.getAudioTracks().length > 0);
        if (!type || (film.getAudioTracks().length && !/,/.test(type))) {
          if (wantMic) throw Object.assign(new Error("Recording cancelled: this browser cannot record sound with the video, so the microphone would be lost."), { name: "VidAudio" });
          if (film.getAudioTracks().length) note += " The sound was left out: this browser cannot record it with the video.";
          for (const a of film.getAudioTracks()) film.removeTrack(a);
          type = vidType(false);
        }
        if (shr.open) shr.close();
        if (kiosk) setKiosk(false);
        if (wizOpen()) wizard.close?.();
        setInk(null);
        setZoom(false);
        applySound(wantSound);
        document.body.classList.add("rec");
        for (const t of BLOCK) addEventListener(t, swallow, { capture: true });
        moved = true;
        // the first slide waits off camera, then plays from its entrance
        await reach(order[0]);
        await wait(VID_IN_MS);
        if (run.stop) throw Object.assign(new Error("Recording stopped before it began."), { name: "VidStop" });
        const chunks = [];
        rec = new MediaRecorder(film, { ...(type ? { mimeType: type } : {}), videoBitsPerSecond: 8e6 });
        rec.ondataavailable = e => e.data.size && chunks.push(e.data);
        const done = new Promise(ok => rec.addEventListener("stop", ok, { once: true }));
        const t0 = performance.now();
        rec.start(1000);
        // captions and voice run as in kiosk mode, without its rotation: show() restarts them on every slide
        capOn = wantCc;
        voiceOn = wantVoice;
        paintCap();
        paintVoice();
        replayEntrance();
        if (capOn) capEnter();
        if (voiceOn) voiceEnter();
        for (const [i, n] of order.entries()) {
          if (run.stop) break;
          document.title = `● REC ${i + 1}/${order.length} · ${title}`;
          await reach(n);
          const at = performance.now();
          await wait(VID_IN_MS + STEP);
          for (let k = 0; k < 60 && !run.stop; k++) {
            // a timed slide (Brand Grid) reports how long its autoplay still runs: let it finish rather than skip it
            for (let r; !run.stop && (r = slides[cur].remaining?.() || 0) > 0; ) await wait(Math.min(r, 1000));
            if (run.stop || !slides[cur].onNext?.()) break;
            sfx.touch?.();
            sfx.step?.(1);
            await wait(STEP);
          }
          // hold until the captions have aired and the voice has finished
          if (capOn) await wait(at + capDwell(cur) - performance.now());
          while (voiceOn && voiceBusy() && !run.stop && performance.now() - at < VOICE_HOLD_MS) await wait(200);
        }
        await wait(STEP);
        const secs = (performance.now() - t0) / 1000;
        // ending the share stops the recorder on its own
        if (rec.state !== "inactive") rec.stop();
        await done;
        document.title = title;
        const mime = (rec.mimeType || type || "video/webm").split(";")[0],
          ext = /mp4/.test(mime) ? "mp4" : "webm",
          blob = new Blob(chunks, { type: mime }),
          name = `${stem}.${ext}`,
          { width, height } = track.getSettings();
        vidKeep(blob, name);
        const ss = Math.round(secs);
        note =
          `Recorded ${name} (${order.length} slide${order.length === 1 ? "" : "s"}, ${ss < 90 ? `${ss} s` : `${Math.floor(ss / 60)} min ${ss % 60} s`}, ${vidSize(blob.size)}` +
          (width && height ? `, ${width}x${height}` : "") +
          `${run.stop ? ", stopped early" : ""}). Play it below, then Save video… to choose where it goes.` +
          note;
      } catch (e) {
        const name = e?.name;
        if (name !== "VidStop") console.warn("CracktroDeck: video recording failed", e);
        note =
          name === "NotAllowedError" || name === "AbortError"
            ? "Recording cancelled: the browser was not allowed to share this tab."
            : ["VidTab", "VidStop", "VidMic", "VidAudio", "VidSlide"].includes(name)
              ? e.message
              : `Video recording failed: ${e?.message || e}`;
        failed = true;
      } finally {
        if (rec?.state === "recording") rec.stop();
        for (const t of [...(stream?.getTracks() || []), ...(mic?.getTracks() || [])]) t.stop();
        mix?.close().catch(() => {});
        for (const t of BLOCK) removeEventListener(t, swallow, { capture: true });
        if (capOn) {
          capOn = false;
          cc = null;
          ccPaint();
          paintCap();
        }
        if (voiceOn) {
          voiceOn = false;
          vc = null;
          voiceStop();
          paintVoice();
        }
        if (moved) applySound(loud);
        document.body.classList.remove("rec");
        document.title = title;
        if (moved) {
          ret = keepRet;
          if (view !== keepView) setView(keepView, true);
          restoring = true;
          try {
            if (back >= 0) show(back, true);
          } finally {
            restoring = false;
          }
        }
        if (vidRun === run) vidRun = null;
        shrVidBtn.disabled = false;
        openShare();
        if (shr.open) {
          shrAsVideo.checked = true;
          if ([...shrTour.options].some(o => o.value === keepTour)) shrTour.value = keepTour;
          for (const n of keepOff) pdfOff.add(n);
          shrStep.value = String(vidStepS);
          shrPaint();
          pdfSay(note, failed);
          if (failed || !vidOut) shrVidBtn.focus();
          else {
            shrVidSave.focus();
            shrVidOut.scrollIntoView({ block: "nearest" });
          }
        }
      }
      function vidStop() {
        run.stop = true;
        run.wake?.();
      }
    }
    const vidSize = b => (b < 1048576 ? `${Math.max(1, Math.round(b / 1024))} KB` : `${(b / 1048576).toFixed(1)} MB`);
    // The recording stays in this page until it is saved or discarded: a silent download can land in a folder the
    // reader never sees, or nowhere in an embedded browser, so saving is an explicit step with a visible result.
    function vidKeep(blob, name) {
      if (vidOut) URL.revokeObjectURL(vidOut.url);
      const file = new File([blob], name, { type: blob.type.split(";")[0] });
      vidOut = { file, url: URL.createObjectURL(blob) };
      shrVidPlay.src = vidOut.url;
      shrVidShare.hidden = !navigator.canShare?.({ files: [file] });
    }
    // Save video… asks where to save it (the File System Access picker, Chromium) and names the file it wrote; other
    // browsers get a regular download, and the player's own menu (right-click, Save video as) still works
    async function vidSave() {
      const o = vidOut;
      if (!o) return;
      const pick = /** @type {any} */ (window).showSaveFilePicker;
      if (pick) {
        try {
          const ext = o.file.name.split(".").pop(),
            fh = await pick({ suggestedName: o.file.name, types: [{ description: `${ext.toUpperCase()} video`, accept: { [o.file.type]: [`.${ext}`] } }] }),
            w = await fh.createWritable();
          await w.write(o.file);
          await w.close();
          return pdfSay(`Saved ${fh.name} in the folder you chose.`);
        } catch (e) {
          if (e?.name === "AbortError") return;
          console.warn("CracktroDeck: save picker failed, downloading instead", e);
        }
      }
      const a = h("a", { href: o.url, download: o.file.name });
      document.body.append(a);
      a.click();
      a.remove();
      pdfSay(`Sent ${o.file.name} to this browser's downloads. Not there? Right-click the video and choose Save video as.`);
    }
    function vidShare() {
      const o = vidOut;
      o && navigator.share({ files: [o.file], title: o.file.name }).catch(e => e?.name !== "AbortError" && pdfSay(`Sharing failed: ${e?.message || e}`, true));
    }
    function vidDrop() {
      if (!vidOut) return;
      URL.revokeObjectURL(vidOut.url);
      vidOut = null;
      shrVidPlay.removeAttribute("src");
      shrVidPlay.load();
      pdfSay("");
      shrPaint();
      shrVidBtn.focus();
    }

    // ---------- kiosk lobby ----------
    // Applies a link's launch options. Sound waits for the lobby's click on a kiosk link (an AudioContext needs a
    // gesture); CC and voice set the preferences kiosk mode starts with.
    /** @type {{ kiosk?: boolean, sound?: boolean, cc?: boolean, voice?: boolean } | null} */
    let lobby = null;
    const applySound = on => {
      if (on != null) setSound(on);
    };
    function launch(o) {
      if (o.cc != null) capPref = o.cc;
      if (o.voice != null) voicePref = o.voice && VOICE;
      if (!o.kiosk) return applySound(o.sound);
      openLobby(o);
    }
    const lbyInfo = h("p", { class: "lby-s" });
    const lbyGo = h(
      "button",
      {
        class: "lby-go",
        type: "button",
        onclick: e => {
          e.stopPropagation();
          startLobby();
        },
      },
      svgElement("svg", { viewBox: "0 0 24 24", fill: "currentColor", "aria-hidden": "true" }, path("M7 4.5v15a1 1 0 0 0 1.5.86l12.5-7.5a1 1 0 0 0 0-1.72L8.5 3.64A1 1 0 0 0 7 4.5z")),
      "Start"
    );
    const lby = h(
      "div",
      { class: "lby", role: "dialog", "aria-modal": "true", "aria-labelledby": "lby-t", "aria-describedby": "lby-s" },
      h("p", { class: "lby-k" }, "Kiosk"),
      h("h1", { class: "lby-t", id: "lby-t" }, document.title || "Slides"),
      lbyInfo,
      lbyGo,
      h(
        "button",
        {
          class: "lby-x",
          type: "button",
          onclick: e => {
            e.stopPropagation();
            closeLobby();
          },
        },
        "Browse the slides instead (Esc)"
      )
    );
    lbyInfo.id = "lby-s";
    for (const t of ["touchstart", "touchend"]) lby.addEventListener(t, e => e.stopPropagation(), { passive: true });
    function openLobby(o) {
      if (kiosk) setKiosk(false);
      for (const d of [fz, smp, shr]) if (d.open) d.close();
      if (wizOpen()) wizard.close?.();
      lobby = o;
      const parts = ["Fullscreen", "auto-advance"];
      if (view) parts.push(`${view.tour ? "tour" : "view"}: ${view.title}`);
      if (config.sound) parts.push(`sound ${(o.sound ?? !sfx.muted) ? "on" : "off"}`);
      if (capPref) parts.push("captions");
      if (voicePref) parts.push("voice");
      lbyInfo.textContent = parts.join(" · ");
      // the lobby joins the page only while it waits: an aria-modal element would otherwise hold the kiosk rotation
      document.body.append(lby);
      document.body.classList.add("lobby");
      lbyGo.focus();
    }
    function closeLobby(reconnect = true) {
      lobby = null;
      lby.remove();
      document.body.classList.remove("lobby");
      if (reconnect) post({ t: "hello" }, true); // a presenter window's reply was ignored while the lobby waited
    }
    // replays the current slide from its entrance (CSS animations and enter state)
    function replayEntrance() {
      const el = slides[cur].el;
      el.classList.remove("active");
      void el.offsetWidth;
      el.classList.add("active");
      clockOff = 0;
      slides[cur].enter?.(1);
    }
    // the Start click: sound, the current slide's entrance replayed from the top, then kiosk mode (fullscreen, CC, voice)
    function startLobby() {
      const o = lobby;
      if (!o) return;
      closeLobby();
      applySound(o.sound);
      replayEntrance();
      setKiosk(true);
      sfx.techno(slides[cur].techno || 0);
    }

    // ---------- embed ----------
    // An embed link (?slide=<id>&embed=1; the share dialog writes the iframe code) shows one slide as an illustration:
    // no navigation or sound. A cited slide can expose its references outside the inert stage. Like kiosk mode it plays on its own: the
    // slide's steps (onNext) run every quarter kiosk interval, each once a timed slide's remaining() autoplay is over;
    // after the last step (or for a slide without steps) the
    // slide holds, then replays from its entrance. Scrolling back into view replays it; out of view, the timer stops.
    function embedPlay() {
      const STEP_MS = Math.max(500, KIOSK_MS / 4),
        HOLD_MS = Math.max(500, KIOSK_MS - STEP_MS);
      let t = null,
        seen = true;
      const arm = (ms, fn) => {
        clearTimeout(t);
        t = setTimeout(fn, ms);
      };
      const step = () => {
        const r = slides[cur].remaining?.() || 0;
        if (r > 0) return arm(r, step);
        if (slides[cur].onNext?.()) return arm(STEP_MS, step);
        arm(HOLD_MS, () => {
          replayEntrance();
          arm(STEP_MS, step);
        });
      };
      arm(STEP_MS, step);
      if (!("IntersectionObserver" in window)) return;
      new IntersectionObserver(([e]) => {
        if (e.isIntersecting === seen) return;
        seen = e.isIntersecting;
        if (!seen) return clearTimeout(t);
        replayEntrance();
        arm(STEP_MS, step);
      }).observe(document.documentElement);
    }

    // ---------- closed captioning ----------
    // Kiosk mode starts captioned; C (or the CC dock button in kiosk mode) toggles it. Captions run kiosk mode like a muted TV in a bar or an airport gate: two
    // speakers talk each slide through as roll-up speech-to-text, >> marking each change of speaker. Their lines are
    // precomputed per slide id in config.captions.scripts (alternating speakers); a slide without one reads its heading
    // and slides.md summary. Each slide stays up until its conversation ends (at least the kiosk interval). Captions
    // advance from the runtime frame loop: no timers, three DOM rows.
    const CAP = config.captions || {},
      CAP_WPS = 3.2, // caption words per second, the pace of live speech-to-text
      CAP_COLS = 40; // characters per caption row
    const authoredCaptions = id => lockedIds.has(id) ? undefined : CAP.scripts?.[id] ?? window.CracktroReading?.[id]?.captions;
    const capLines = i => {
      const s = slides[i],
        lines = authoredCaptions(s.id);
      if (Array.isArray(lines) && lines.length) return lines;
      const summary = (fzIndex ??= fzBuild())[i]?.summary;
      return [`Now showing: ${headingText(s) || label(s)}.`, summary || (s.notes || "").split("\n")[0].replace(/^[A-Z][A-Za-z]{0,15}:\s+/, "")].filter(Boolean);
    };
    // deterministic pseudo-random bursts of 1-3 words, so a slide's airtime is known before it airs
    const capRnd = k => {
      const x = Math.sin(k * 12.9898 + 78.233) * 43758.5453;
      return x - Math.floor(x);
    };
    const capPlans = new Map();
    const capPlan = i => {
      if (capPlans.has(i)) return capPlans.get(i);
      const ev = [];
      let at = 1200,
        k = i * 97;
      capLines(i).forEach((line, turn) => {
        if (turn) at += 900;
        ev.push({ at, turn });
        const words = String(line).toUpperCase().split(/\s+/).filter(Boolean);
        for (let w = 0; w < words.length;) {
          const n = 1 + Math.floor(capRnd(k++) * 3);
          ev.push({ at, turn, text: words.slice(w, w + n).join(" ") });
          at += (n / CAP_WPS) * 1000 * (0.7 + capRnd(k++) * 0.6);
          w += n;
        }
      });
      const plan = { ev, dur: at + 3000 };
      capPlans.set(i, plan);
      return plan;
    };
    const capDwell = i => capPlan(i).dur;
    let cc = null;
    const ccPaint = () => [...ccRows.children].forEach((d, k) => (d.textContent = cc ? (cc.rows[cc.rows.length - 3 + k] ?? "") : ""));
    const ccWraps = text => {
      const row = cc.rows[cc.rows.length - 1];
      return row.length + 1 + text.length > CAP_COLS && row !== ">>";
    };
    const ccPut = text => {
      const last = cc.rows.length - 1;
      if (ccWraps(text)) cc.rows.push(text);
      else cc.rows[last] += ` ${text}`;
      if (cc.rows.length > 3) cc.rows.splice(0, cc.rows.length - 3);
    };
    function capEnter() {
      cc = { t0: performance.now(), plan: capPlan(cur), i: 0, rows: [""] };
      ccPaint();
    }
    function capFrame() {
      if (!cc) return;
      const now = performance.now(),
        { plan, t0 } = cc;
      let dirty = false;
      for (; cc.i < plan.ev.length && t0 + plan.ev[cc.i].at <= now; cc.i++) {
        const e = plan.ev[cc.i];
        if (e.text == null) {
          if (e.turn) cc.rows.push(">>");
          else cc.rows[cc.rows.length - 1] = ">>";
        } else if (REDUCED) {
          // reduced motion: a whole row lands at once, on the plan's timing, so no row scrolls off unread
          ccPut(e.text);
          for (let n; (n = plan.ev[cc.i + 1]) && n.text != null && n.turn === e.turn && !ccWraps(n.text); cc.i++) ccPut(n.text);
        } else ccPut(e.text);
        dirty = true;
      }
      if (dirty) ccPaint();
    }
    const paintCap = () => {
      const lbl = capOn ? "Turn off closed captions (CC)" : "Turn on closed captions (CC)";
      ccb.setAttribute("aria-pressed", String(capOn));
      ccb.setAttribute("aria-label", `${lbl} (C)`);
      ccb.title = `${lbl} (C)`;
      document.body.classList.toggle("cc-on", capOn);
    };
    function setCap(on) {
      on = !!on && !readingMode;
      if (on === capOn) return on;
      capOn = on;
      if (on) {
        if (!kiosk) setKiosk(true);
        capEnter();
      } else {
        cc = null;
        ccPaint();
      }
      paintCap();
      kioskArm();
      return on;
    }
    const toggleCap = () => setCap((capPref = !capOn));
    paintCap();

    // ---------- step descriptions ----------
    // Every consumed step gets a short text description, announced once the step settles through a polite live
    // region (screen readers speak it; it never steals focus). The text is, in order: the slide's describe(step,
    // total, direction), the slides.md Steps item for that step (captions.js `steps`, or reading.js), or a derived
    // summary of the text blocks the step made visible (data-say on a block or an ancestor overrides its words).
    // The diagnose library (engine/diagnose.js) calls the same functions per animation sub-step, so its descriptions
    // and the live announcements agree. Nothing runs until a step is taken.
    const stepLive = h("div", { class: "cr-live", role: "status", "aria-live": "polite", "aria-atomic": "true" });
    document.body.append(stepLive);
    /** @type {CracktroDeck.StepAnnouncement[]} */
    const stepLog = [];
    const authoredSteps = (/** @type {string} */ id) => {
      if (lockedIds.has(id)) return null;
      const list = CAP.steps?.[id] ?? window.CracktroReading?.[id]?.steps;
      return Array.isArray(list) ? list : null;
    };
    const STEP_SKIP = /^(script|style|template|noscript|defs|title|desc)$/;
    // Visible text blocks of the current slide, in DOM order: Map<block element, text>. A block is the nearest
    // non-inline ancestor of an element with its own text (or an img with alt, or role=img with a label); it counts
    // as visible when one of its text elements renders at effective opacity >= 0.5 inside the stage.
    function stepTexts(root = slides[cur]?.el) {
      /** @type {Map<Element, string>} */
      const out = new Map();
      if (!root) return out;
      const sr = stage.getBoundingClientRect();
      const opacityOf = (/** @type {Element} */ el) => {
        let o = 1;
        for (let n = /** @type {Element | null} */ (el); n && n !== stage; n = n.parentElement) o *= Number(getComputedStyle(n).opacity);
        return o;
      };
      for (const el of root.querySelectorAll("*")) {
        if (STEP_SKIP.test(el.localName) || el.closest('[aria-hidden="true"], .notes, .cr-notes')) continue;
        const media = el.localName === "img" ? el.getAttribute("alt") : el.getAttribute("role") === "img" ? el.getAttribute("aria-label") : null;
        const own = media ?? [...el.childNodes].filter(n => n.nodeType === 3).map(n => n.textContent).join(" ").replace(/\s+/g, " ").trim();
        if (!own) continue;
        let block = el;
        if (media == null)
          while (block.parentElement && block !== root && /^(inline|contents)$/.test(getComputedStyle(block).display) && block.parentElement !== root) block = block.parentElement;
        if (out.has(block)) continue;
        if (el.checkVisibility && !el.checkVisibility({ visibilityProperty: true })) continue;
        const r = el.getBoundingClientRect();
        if (r.width < 1 || r.height < 1 || r.right <= sr.left || r.bottom <= sr.top || r.left >= sr.right || r.top >= sr.bottom) continue;
        if (opacityOf(el) < 0.5) continue;
        const say = block.closest("[data-say]")?.getAttribute("data-say");
        const text = say ?? (media ?? block.getAttribute("aria-label") ?? block.textContent ?? "").replace(/\s+/g, " ").trim();
        if (text) out.set(block, text);
      }
      return out;
    }
    /** @returns {CracktroDeck.StepCapture} */
    const stepCapture = () => (readingMode || cur < 0 ? null : { index: cur, steps: /** @type {[number, number] | null} */ (slideSteps()), texts: stepTexts() });
    /** The description of the current step relative to `before` (a stepCapture), without announcing it. @returns {CracktroDeck.StepAnnouncement} */
    function stepDescribe(/** @type {CracktroDeck.StepCapture} */ before, direction = 1) {
      const s = slides[cur], st = slideSteps(), k = st ? st[0] : 0, n = st ? st[1] : 0;
      const after = stepTexts(), was = before?.texts ?? new Map();
      const shown = [], hidden = [];
      for (const [el, t] of after) if (was.get(el) !== t) shown.push(t);
      for (const [el, t] of was) if (!after.has(el)) hidden.push(t);
      const uniq = (/** @type {string[]} */ a) => [...new Set(a)];
      let text = "";
      /** @type {CracktroDeck.StepAnnouncement["source"]} */
      let source = "none";
      const custom = s.describe?.call(s, k, n, direction);
      const authored = authoredSteps(s.id || "")?.[k - 1];
      if (typeof custom === "string" && custom.trim()) { text = custom.trim(); source = "slide"; }
      else if (direction > 0 && typeof authored === "string" && authored.trim()) { text = authored.trim(); source = "authored"; }
      else if (shown.length) {
        const items = uniq(shown).map(t => (t.length > 120 ? `${t.slice(0, 119)}…` : t));
        text = items.slice(0, 6).join(". ") + (items.length > 6 ? `. And ${items.length - 6} more.` : "");
        source = "derived";
      } else if (hidden.length) {
        text = `Removed: ${uniq(hidden).slice(0, 3).join(". ")}`;
        source = "derived";
      }
      const where = n ? `${direction < 0 ? "Back to step" : "Step"} ${k} of ${n}` : "";
      return {
        id: s.id || "", index: cur, step: k, steps: n, direction: direction < 0 ? -1 : 1, source, text,
        announcement: [where, text].filter(Boolean).join(". "),
        shown: uniq(shown), hidden: uniq(hidden),
      };
    }
    let stepSeq = 0;
    /** @type {CracktroDeck.StepCapture} */
    let stepPending = null;
    function stepAnnounce(/** @type {number} */ direction, /** @type {CracktroDeck.StepCapture} */ before) {
      if (!before) return;
      // a burst of steps announces once, from the state before the first of them
      if (!stepPending || stepPending.index !== before.index) stepPending = before;
      const seq = ++stepSeq;
      settlement
        .whenSettled({ timeout: 2000 })
        .catch(() => null)
        .then(() => {
          if (seq !== stepSeq || !stepPending || cur !== stepPending.index || readingMode) return;
          const d = stepDescribe(stepPending, direction);
          stepPending = null;
          stepLog.push(d);
          if (stepLog.length > 50) stepLog.shift();
          // clear first so a repeated sentence is spoken again
          stepLive.textContent = "";
          requestAnimationFrame(() => (stepLive.textContent = d.announcement));
          dispatchEvent(new CustomEvent("cracktro:announce", { detail: d }));
        });
    }

    // ---------- voice ----------
    // V (or the voice button in the kiosk dock) reads each slide's caption lines aloud. A recorded voice track comes
    // first: config.voice (voice/index.js, generated by .github/skills/cracktro/tts/voice.mjs) maps each slide id to
    // [caption hash, duration s] of its same-origin file <base><id>.webm (base "voice/"); the file plays only while the
    // FNV-1a hash of the slide's live caption lines matches, so edited captions never play stale audio. Without
    // captions.js (a bare static server or file://) nothing can be checked, so the file plays as generated from the
    // same slides.md. Otherwise (no track, stale or failed file, no WebM/Opus) the browser's native speech synthesis
    // reads them (no network: only voices with localService are used, never the unspecified browser default, so a browser with
    // no local voice, or one still loading its list, stays silent), alternating two voices (or two pitches) for the
    // two speakers.
    // With neither the button stays disabled and V does nothing. Voice starts kiosk mode if needed, ends with
    // it, and holds a kiosk slide until its last line is spoken: at most VOICE_HOLD_MS past the dwell, timed from the
    // dwell's end and restarted with every new countdown, so a stalled engine never freezes the rotation. The first
    // utterance is spoken inside the V or K gesture that turned it on.
    const VOICE_HOLD_MS = 60000;
    /** @type {{ done: boolean } | null} */
    let vc = null;
    // Web Speech only tunes voice, rate, pitch and volume (no styles; browsers ignore SSML), so a relaxed sports-anchor
    // read comes from ranking voices (natural/neural first, warm broadcast-style names next, novelty and robotic voices
    // never), a touch lower pitch and an unhurried rate; each caption line is its own utterance, so lines get a beat.
    const VOICE_RATE = 0.98,
      VOICE_PITCH = 0.92;
    const VOICE_NOVELTY = /\b(albert|bad news|bahh|bells|boing|bubbles|cellos|wobble|deranged|good news|hysterical|jester|junior|organ|princess|superstar|trinoids|whisper|zarvox)\b/i,
      VOICE_ROBOTIC = /\b(eddy|flo|grandma|grandpa|reed|rocko|sandy|shelley|fred|ralph|kathy|espeak)\b/i,
      VOICE_NATURAL = /natural|neural|premium|enhanced|studio/i,
      VOICE_ANCHOR = /\b(andrew|guy|davis|brian|christopher|eric|roger|steffan|aria|jenny|ava|emma|michelle|evan|nathan|tom|alex|aaron|samantha|allison|zoe|daniel)\b/i;
    const voiceScore = (/** @type {SpeechSynthesisVoice} */ v) => (VOICE_NATURAL.test(v.name) ? 4 : 0) + (VOICE_ANCHOR.test(v.name) ? 2 : 0) + (VOICE_ROBOTIC.test(v.name) ? -3 : 0);
    const voicePick = () => {
      const all = (TTS.getVoices?.() || []).filter(v => v.localService && !VOICE_NOVELTY.test(v.name)),
        lang = (document.documentElement.lang || navigator.language || "en").slice(0, 2).toLowerCase(),
        mine = all.filter(v =>
          String(v.lang || "")
            .toLowerCase()
            .startsWith(lang)
        ),
        pool = (mine.length ? mine : all)
          .map((v, i) => ({ v, s: voiceScore(v) * 100 - i }))
          .sort((a, b) => b.s - a.s)
          .map(x => x.v),
        first = pool[0] || null;
      return [first, pool[1] || first];
    };
    // the sync key of generate-time captionHash (cracktro skill build/slides.js): FNV-1a 32-bit over the joined turns
    const voiceHash = (/** @type {string[]} */ lines) => {
      const text = lines.join("\n");
      let x = 0x811c9dc5;
      for (let i = 0; i < text.length; i++) x = Math.imul(x ^ text.charCodeAt(i), 0x01000193) >>> 0;
      return x.toString(16).padStart(8, "0");
    };
    /** @type {HTMLAudioElement | null} */
    let va = null;
    /** @returns {string | null} */
    const voiceClip = (/** @type {number} */ i) => {
      if (locks.has(slides[i])) return null;
      const id = slides[i].id,
        rec = REC && VT.slides[id],
        lines = authoredCaptions(id),
        base = typeof VT?.base === "string" && /^[\w./-]*$/.test(VT.base) ? VT.base : "voice/";
      if (!Array.isArray(rec) || !/^[\w-]+$/.test(id)) return null;
      // Without a published script the recorded voice is unverified, but still preferred to the fallback.
      if (Array.isArray(lines) && rec[0] !== voiceHash(lines.map(String))) return null;
      return `${base}${id}.webm`;
    };
    // The voice clip check that voiceClip runs, without playing anything or needing an audio-capable browser.
    /** @returns {CracktroDeck.VoiceStatus} */
    const voiceStatus = (/** @type {number} */ i) => {
      const id = slides[i].id || "",
        rec = VT?.slides[id],
        lines = authoredCaptions(id);
      if (!Array.isArray(rec)) return "missing";
      if (!Array.isArray(lines)) return "unverified";
      return rec[0] === voiceHash(lines.map(String)) ? "synced" : "stale";
    };
    /** @returns {CracktroDeck.VoiceReport} */
    const voiceSync = () => {
      /** @type {Record<CracktroDeck.VoiceStatus, string[]>} */
      const by = { synced: [], stale: [], missing: [], unverified: [] };
      slides.forEach((s, i) => by[voiceStatus(i)].push(s.id || ""));
      const ids = new Set(slides.map(s => s.id));
      const orphans = Object.keys(VT?.slides || {}).filter(id => !ids.has(id));
      const ok = !by.stale.length && !by.missing.length && !by.unverified.length && !orphans.length;
      return { ok, captions: !!CAP.scripts || slides.some(s => authoredCaptions(s.id)?.length), playable: REC, ...by, orphans };
    };
    // play a slide's recorded file; when it cannot load or start, speech synthesis reads the slide instead
    function voicePlay(/** @type {{ done: boolean }} */ s, /** @type {string} */ src) {
      if (!va) {
        va = new window.Audio();
        va.preload = "auto";
      }
      const a = va,
        fail = () => {
          if (vc !== s || s.done) return;
          dbgSpeech("recorded clip %s failed; falling back to speech synthesis", src);
          a.pause();
          voiceSpeak(s);
        };
      a.onended = () => vc === s && (s.done = true);
      a.onerror = fail;
      a.src = src;
      const p = a.play();
      // an interrupted load (AbortError) is transient: start the same file once more before speech synthesis takes over
      if (p?.catch) {
        p.catch(e => {
          dbgSpeech("clip %s play() rejected: %s", src, e?.name);
          if (e?.name === "AbortError" && vc === s && !s.done) {
            dbgSpeech("retrying interrupted clip %s once", src);
            a.play()?.catch?.(fail);
          } else fail();
        });
      }
    }
    const voiceStop = () => {
      TTS?.cancel();
      if (va) {
        va.onended = va.onerror = null;
        va.pause();
      }
    };
    let voiceWait = false;
    function voiceEnter() {
      voiceStop();
      const s = { done: false };
      vc = s;
      const clip = voiceClip(cur);
      if (clip) {
        dbgSpeech("slide %s: playing recorded clip %s", slides[cur].id, clip);
        voicePlay(s, clip);
      } else {
        if (dbgSpeech.enabled) dbgSpeech("slide %s: no recorded clip (%s); using speech synthesis", slides[cur].id, locks.has(slides[cur]) ? "locked" : REC ? voiceStatus(cur) : "no voice track");
        voiceSpeak(s);
      }
    }
    function voiceSpeak(/** @type {{ done: boolean }} */ s) {
      // a video recording hears only the recorded track: tab capture never carries the system speech engine
      if (!TTS || vidRun) {
        dbgSpeech("speech synthesis skipped for slide %s: %s", slides[cur].id, vidRun ? "video recording" : "unsupported");
        return void (s.done = true);
      }
      const lines = capLines(cur).map(String).filter(Boolean),
        voices = voicePick();
      if (!lines.length) {
        dbgSpeech("slide %s has no caption lines to speak", slides[cur].id);
        return void (s.done = true);
      }
      if (!voices[0]) {
        // no local voice: release the slide; voices load asynchronously, so speak this slide once they arrive
        dbgSpeech("no local voice for slide %s (voiceschanged pending: %s)", slides[cur].id, voiceWait);
        s.done = true;
        if (!voiceWait && !(TTS.getVoices?.() || []).length && TTS.addEventListener) {
          voiceWait = true;
          TTS.addEventListener("voiceschanged", () => ((voiceWait = false), voiceOn && vc === s && voiceSpeak((vc = { done: false }))), { once: true });
        }
        return;
      }
      dbgSpeech("slide %s: speaking %d line(s) with %s / %s", slides[cur].id, lines.length, voices[0].name, voices[1]?.name);
      lines.forEach((line, turn) => {
        const u = new SpeechSynthesisUtterance(line);
        const v = voices[turn % 2];
        u.voice = v;
        u.lang = v.lang;
        // one voice for both speakers: a lower and a higher pitch tell them apart
        u.pitch = voices[0] === voices[1] && turn % 2 ? VOICE_PITCH + 0.2 : VOICE_PITCH;
        u.rate = VOICE_RATE;
        if (turn === lines.length - 1) u.onend = u.onerror = () => (s.done = true);
        TTS.speak(u);
      });
    }
    const voiceBusy = () => !!(vc && !vc.done);
    const paintVoice = () => {
      const lbl = !VOICE ? "Voice is not supported in this browser" : voiceOn ? "Turn off the voice" : "Turn on the voice: read captions aloud";
      vcb.setAttribute("aria-pressed", String(voiceOn));
      vcb.setAttribute("aria-label", VOICE ? `${lbl} (V)` : lbl);
      vcb.title = VOICE ? `${lbl} (V)` : lbl;
    };
    function setVoice(on) {
      const asked = !!on;
      on = asked && VOICE && !readingMode;
      if (asked && !on) dbgSpeech("voice request refused: %s", !VOICE ? "unsupported" : "reading mode");
      if (on === voiceOn) return on;
      dbgSpeech("voice %s", on ? "on" : "off");
      voiceOn = on;
      if (on) {
        if (!kiosk) setKiosk(true);
        voiceEnter();
      } else {
        vc = null;
        voiceStop();
      }
      paintVoice();
      kioskArm();
      return on;
    }
    const toggleVoice = () => {
      if (VOICE) setVoice((voicePref = !voiceOn));
    };
    paintVoice();

    // ---------- animated background ----------
    const ctx = canvas.getContext("2d");
    const hex = c => [1, 3, 5].map(i => parseInt(c.slice(i, i + 2), 16));
    // Each band's THEME sets the base fill, glow palette, grid colour, angle and cell size; values ease between bands.
    // eased background values: base rgb (0-2), grid rgb + minor/major alpha (3-7), cell (8), glow (9), drift (10)
    // a skin's `cell` is clamped to MIN_CELL so a tiny value cannot multiply the lines a repaint draws
    const MIN_CELL = 12;
    const cellOf = c => (Number.isFinite(+c) ? Math.max(MIN_CELL, +c) : DEFAULT_THEME.cell);
    const bgOf = th => [...th.base, ...th.grid, cellOf(th.cell), th.glow ?? 1, th.drift ?? 1];
    let bgv = bgOf(THEME[slides[0].group]);
    let colors = THEME[slides[0].group].pal.map(hex),
      gAng = THEME[slides[0].group].ang;
    const blobs = [0, 1, 2, 3].map(i => ({ a: Math.random() * 6.28, b: Math.random() * 6.28, s: 0.00007 + i * 0.00003 }));
    let REDUCED = reducedMotion();
    motionSubs.add(() => (REDUCED = reducedMotion()));
    // The base fill and soft glows are drawn at a quarter of the CSS size and scaled up by the browser (no visible
    // difference, a fraction of the fill cost); the sharp grid repaints only when its size, angle or colour changes.
    const BG_SCALE = 0.25;
    let gridKey = "";
    const tilec = document.createElement("canvas");
    // glow phase: advances by frame time scaled by the eased drift, so a drift change never jumps the glows
    let bph = 0,
      bpt = null;

    function frame(t) {
      requestAnimationFrame(frame);
      if (readingMode) {
        settlement.frame();
        return;
      }
      const dpr = Math.min(devicePixelRatio || 1, 2);
      const cw = innerWidth,
        ch = innerHeight;
      const bw = Math.round(cw * dpr),
        bh = Math.round(ch * dpr);
      const sw = Math.max(1, Math.round(cw * BG_SCALE)),
        sh = Math.max(1, Math.round(ch * BG_SCALE));
      if (canvas.width !== sw || canvas.height !== sh) {
        canvas.width = sw;
        canvas.height = sh;
      }
      ctx.setTransform(sw / cw, 0, 0, sh / ch, 0, 0);

      const cs = slides[bgN ?? cur] || slides[0],
        th = THEME[cs.group],
        target = th.pal.map(hex),
        bgt = bgOf(th);
      // light <-> dark swaps the base quickly so text never sits on the wrong background for long; a band with a fixed
      // base (Brand Grid's pure white) snaps to it, so its letterbox is never a shade off while the slide enters
      const SNAP = REDUCED || pdfBusy || !!th.fixed?.includes("base");
      bgv = SNAP ? bgt : bgv.map((v, i) => v + (bgt[i] - v) * (i < 3 && Math.abs(bgt[0] - bgv[0]) > 90 ? 0.07 : 0.04));
      colors = SNAP ? target : colors.map((c, i) => c.map((v, k) => v + (target[i][k] - v) * 0.03));

      ctx.globalCompositeOperation = "source-over";
      ctx.fillStyle = `rgb(${Math.round(bgv[0])},${Math.round(bgv[1])},${Math.round(bgv[2])})`; // rounded: the asymptotic ease never floors short of the target
      ctx.fillRect(0, 0, cw, ch);
      // additive glows brighten a dark canvas; "multiply" tints a light one (a band switches at once, never eased)
      ctx.globalCompositeOperation = th.blend === "multiply" ? "multiply" : "lighter";
      const R = Math.max(cw, ch) * 0.55;
      if (!REDUCED && bpt != null) bph += Math.min(t - bpt, 100) * bgv[10];
      bpt = t;
      const bt = bph,
        ga = 0.1 * bgv[9];
      if (ga > 0.002)
        blobs.forEach((b, i) => {
          const x = cw * (0.5 + 0.3 * Math.sin(bt * b.s * 3 + b.a));
          const y = ch * (0.5 + 0.26 * Math.cos(bt * b.s * 2.5 + b.b));
          const [r, g, bl] = colors[i];
          const grd = ctx.createRadialGradient(x, y, 0, x, y, R);
          grd.addColorStop(0, `rgba(${r | 0},${g | 0},${bl | 0},${ga.toFixed(4)})`);
          grd.addColorStop(1, "rgba(0,0,0,0)");
          ctx.fillStyle = grd;
          ctx.fillRect(0, 0, cw, ch);
        });

      // Blueprint pattern: `cell` px minor lines (or dots/crosses at their crossings), a major one every 5, anchored
      // centre-top, turned (around the screen centre) to the band's `ang`; "lines" keeps the horizontals, "none" nothing.
      const gTarget = th.ang;
      gAng = SNAP ? gTarget : gAng + (gTarget - gAng) * 0.035;
      if (Math.abs(gTarget - gAng) < 1e-4) gAng = gTarget;
      const k = Math.min(cw / W, ch / H),
        minor = bgv[8] * k,
        D = Math.hypot(cw, ch) / 2 + minor;
      const gc = `${bgv[3] | 0},${bgv[4] | 0},${bgv[5] | 0}`,
        lmin = `rgba(${gc},${bgv[6]})`,
        lmaj = `rgba(${gc},${bgv[7]})`;
      // eased values settle asymptotically, so the key rounds them: the grid stops repainting once a band change settles
      const pat = PATTERNS.includes(th.pattern) ? th.pattern : "grid";
      const key = [bw, bh, gAng, gc, bgv[6].toFixed(4), bgv[7].toFixed(4), minor.toFixed(2), pat].join();
      if (key !== gridKey) {
        gridKey = key;
        if (gridc.width !== bw || gridc.height !== bh) {
          gridc.width = bw;
          gridc.height = bh;
        }
        const g = gridc.getContext("2d");
        g.setTransform(dpr, 0, 0, dpr, 0, 0);
        g.clearRect(0, 0, cw, ch);
        g.translate(cw / 2, ch / 2);
        g.rotate(gAng);
        const maj = i => !(((i % 5) + 5) % 5);
        const line = i => (maj(i) ? lmaj : lmin);
        const snap = gAng ? v => v : v => Math.round(v);
        const oy = -ch / 2; // horizontal lines stay anchored to the top edge, as before
        const i0 = -Math.ceil(D / minor),
          j0 = Math.floor((-D - oy) / minor);
        if (pat === "grid")
          for (let i = i0; i * minor <= D; i++) {
            g.fillStyle = line(i);
            g.fillRect(snap(i * minor), -D, 1, 2 * D);
          }
        if (pat === "grid" || pat === "lines")
          for (let j = j0; j * minor + oy <= D; j++) {
            g.fillStyle = line(j);
            g.fillRect(-D, snap(j * minor + oy), 2 * D, 1);
          }
        if (pat === "dots" || pat === "cross") {
          // the crossings repeat every 5 cells (major ones at the tile corner), so one device-pixel tile is drawn and
          // filled as a pattern: a repaint costs the same however many cells cover the screen
          const T = Math.max(1, Math.round(5 * minor * dpr)),
            m = T / dpr / 5,
            e = Math.ceil(7 / m),
            snapD = gAng ? v => v : v => Math.round(v * dpr) / dpr;
          if (tilec.width !== T || tilec.height !== T) tilec.width = tilec.height = T;
          const tg = tilec.getContext("2d");
          tg.setTransform(1, 0, 0, 1, 0, 0);
          tg.clearRect(0, 0, T, T);
          tg.setTransform(dpr, 0, 0, dpr, 0, 0);
          // a crossing is a speck of ink, so it gets more alpha than a line; major crossings (both lines major) are larger
          const dmin = `rgba(${gc},${Math.min(1, bgv[6] * 4)})`,
            dmaj = `rgba(${gc},${Math.min(1, bgv[7] * 2.5)})`;
          // crossings just outside the tile draw the arms that wrap into it
          for (let i = -e; i <= 5 + e; i++)
            for (let j = -e; j <= 5 + e; j++) {
              const big = maj(i) && maj(j),
                x = snapD(i * m),
                y = snapD(j * m);
              tg.fillStyle = big ? dmaj : dmin;
              if (pat === "dots") {
                const r = big ? 3 : 2;
                tg.fillRect(x - (r >> 1), y - (r >> 1), r, r);
              } else {
                const a = big ? 6 : 3;
                tg.fillRect(x - a, y, 2 * a + 1, 1);
                tg.fillRect(x, y - a, 1, a);
                tg.fillRect(x, y + 1, 1, a);
              }
            }
          const fill = g.createPattern(tilec, "repeat");
          fill.setTransform(new DOMMatrix([1 / dpr, 0, 0, 1 / dpr, 0, oy]));
          g.fillStyle = fill;
          g.fillRect(-D, -D, 2 * D, 2 * D);
        }
      }

      if (capOn) capFrame();
      if (!lobby && !parked() && !evdOpen() && !pdfStill) slides[cur]?.tick?.(clockPin ?? t - clockOff);
      if (!lobby && cur >= 0) capLoops(slides[cur].el, t);
      paintSteps();
      if (PRESENTER) pvTick();
      settlement.frame();
    }

    // ---------- low vision reading view ----------
    const READING_KEY = storeKey("cracktro-display-mode");
    const PALETTE_KEY = storeKey("cracktro-reading-palette");
    const readPref = key => {
      try { return localStorage.getItem(key); } catch { return null; }
    };
    const saveReadPref = (key, value) => {
      try { localStorage.setItem(key, value); } catch { /* Private or file previews may not have storage. */ }
    };
    const readButton = (text, onclick) => h("button", { type: "button", onclick }, text);
    const readTitle = h("h1", { tabIndex: -1, id: "cracktro-read-title", "aria-describedby": "cracktro-read-status" });
    const readStatus = h("p", { id: "cracktro-read-status" });
    const readArticle = h("article", { "aria-labelledby": readTitle.id });
    const readBlocks = h("div");
    const readSlides = h("select", { onchange: () => readGo(Number(readSlides.value)) });
    const readPrev = readButton("Previous slide", () => readGo(readOrder[readAt - 1]));
    const readNext = readButton("Next slide", () => readGo(readOrder[readAt + 1]));
    const readPalette = h("select", {
      onchange: () => {
        reader.dataset.palette = readPalette.value;
        saveReadPref(PALETTE_KEY, readPalette.value);
      },
    }, h("option", { value: "light" }, "Light"), h("option", { value: "dark" }, "Dark"));
    const reader = h("main", { class: "cracktro-reader", hidden: true, "aria-label": "Low vision reading view" },
      h("div", { class: "cracktro-read-controls" },
        readButton("Back to stage", () => setDisplayMode("stage", true, true)),
        sourceNumbers.size ? readButton("Browse bibliography", openBibliography) : null,
        h("label", {}, "Color palette", readPalette)
      ),
      readStatus,
      readArticle,
      h("nav", { class: "cracktro-read-controls", "aria-label": "Slide navigation" },
        readPrev, readNext, h("label", {}, "Jump to slide", readSlides)
      )
    );
    readArticle.append(readTitle, readBlocks);
    const palette = readPref(PALETTE_KEY);
    reader.dataset.palette = readPalette.value = palette === "dark" || (palette !== "light" && matchMedia("(prefers-color-scheme: dark)").matches) ? "dark" : "light";
    if (!EMBED && !PRESENTER) document.body.append(reader);
    const allReadSlides = slides.map((_, i) => i);
    let readOrder = [], readAt = -1, readCurrent = -1;
    const readHeading = s => (!locks.has(s) && publishedReading?.[s.id]?.heading) || headingText(s) || s.id;
    function readGo(n) {
      if (n == null) return;
      go(n);
      readTitle.focus();
    }
    /** @param {CracktroDeck.ReadingBlock} block */
    function readBlock(block) {
      if (block.type === "text") return h("p", {}, block.text);
      if (block.type === "code") return h("pre", {}, h("code", {}, ansiParse(block.text).flatMap((runs, i) => (i ? ["\n", ...ansiRuns(runs)] : ansiRuns(runs)))));
      if (block.type === "table")
        return h("table", {},
          h("caption", {}, block.caption),
          h("thead", {}, h("tr", {}, block.columns.map(col => h("th", { scope: "col" }, col)))),
          h("tbody", {}, block.rows.map(row => h("tr", {}, row.map(cell => h("td", {}, String(cell))))))
        );
      throw new Error("CracktroDeck: unknown reading block type");
    }
    function paintReader(n) {
      const order = view?.order || allReadSlides;
      if (order !== readOrder) {
        readOrder = order;
        readSlides.replaceChildren(...order.map(i => h("option", { value: String(i) }, readHeading(slides[i]))));
      }
      readAt = order.indexOf(n);
      readSlides.value = String(n);
      readPrev.disabled = readAt <= 0;
      readNext.disabled = readAt === order.length - 1;
      readStatus.textContent = `Slide ${readAt + 1} of ${order.length}`;
      const rule = locks.get(slides[n]);
      if (rule) {
        if (n !== readCurrent) {
          readTitle.textContent = "Slide locked";
          readBlocks.replaceChildren(...lockDetails(rule).filter(Boolean));
          window.scrollTo(0, 0);
        }
        readCurrent = n;
        paintLock(readBlocks, rule);
        return;
      }
      if (n === readCurrent) return;
      readCurrent = n;
      const s = slides[n],
        meta = publishedReading?.[s.id],
        summary = s.reading?.summary || meta?.summary,
        blocks = s.reading?.blocks || meta?.blocks || [],
        captions = authoredCaptions(s.id) ?? [];
      readTitle.textContent = readHeading(s);
      readBlocks.replaceChildren(
        ...(summary ? [h("p", {}, summary)] : []),
        ...blocks.map(readBlock),
        ...(!isBibliography(n) && !blocks.length && (meta?.needsDetail || (!summary && !captions.length)) ? [h("p", {}, "A full reading version is not available for this slide.")] : []),
        ...(isBibliography(n) ? [bibliographyIndex()] : []),
        ...(citations(n).length ? [sourceList(n)] : []),
        ...(captions.length ? [h("section", { "aria-labelledby": "cracktro-read-captions" },
          h("h2", { id: "cracktro-read-captions" }, "Closed captions"),
          captions.map(turn => h("p", {}, turn))
        )] : [])
      );
      window.scrollTo(0, 0);
    }
    /** @param {"stage" | "reading"} [mode] */
    function setDisplayMode(mode, persist = false, focus = false) {
      if (mode === undefined) return readingMode ? "reading" : "stage";
      if (mode !== "stage" && mode !== "reading") throw new Error(`CracktroDeck: unknown display mode "${mode}"`);
      if (EMBED || PRESENTER) return "stage";
      const on = mode === "reading";
      if (on && (pdfBusy || vidRun)) throw new Error("CracktroDeck: finish exporting before opening the reading view");
      if (persist) {
        saveReadPref(READING_KEY, mode);
        const url = new URL(location.href);
        url.searchParams.set("view", mode);
        history.replaceState(null, "", url);
      }
      if (on === readingMode) return mode;
      readingMode = on;
      if (on) {
        liveSlide.stop();
        if (lobby) closeLobby(false);
        if (linked) {
          post({ t: "bye" });
          setLinked(false);
        }
        for (const dialog of [accessibility, fz, smp, shr, tmr]) if (dialog.open) dialog.close();
        evdDrop();
        if (wizOpen()) wizard.close?.();
        phone.close();
        if (kiosk) setKiosk(false);
        if (redT) {
          clearTimeout(redT);
          redT = bgN = pendingGo = null;
          slides[cur].el.classList.remove("fadeout");
          wash.classList.remove("cover");
          wash.classList.toggle("on", !!slides[cur].red);
          wash.style.transitionDuration = "";
          paintLight(THEME[slides[cur].group]);
        }
        setInk(null);
        setZoom(false);
        jumpBuf = "";
        clearTimeout(jumpT);
        sfx.cut();
        sfx.techno(0);
        bpt = null;
        readingPaused = performance.now();
      }
      reader.hidden = !on;
      for (const element of [document.documentElement, document.body]) element.classList.toggle("cracktro-reading", on);
      window.dispatchEvent(new CustomEvent("cracktro:stage-visibility", { detail: { source: "cracktro", visible: !on } }));
      settlement.invalidate();
      if (on) {
        readCurrent = -1;
        if (cur >= 0) paintReader(cur);
        if (focus) readTitle.focus();
      } else {
        refreshLiveSlide(cur, false);
        if (readingNeedsEnter) replayEntrance();
        else clockOff += performance.now() - readingPaused;
        readingNeedsEnter = false;
        sfx.techno(slides[cur]?.techno || 0);
        window.scrollTo(0, 0);
        if (focus) (accessibilityLauncher || smBtn).focus({ preventScroll: true });
      }
      return mode;
    }

    if (!EMBED && !PRESENTER && (displayParam(new URLSearchParams(location.search)) ?? readPref(READING_KEY)) === "reading") {
      setDisplayMode("reading");
    }
    followHash();
    if (EMBED) {
      if (sourceNumbers.size && (citations(cur).length || isBibliography(cur))) document.body.append(h("button", {
        class: "cr-bib-embed", type: "button", "aria-haspopup": "dialog", onclick: openBibliography,
      }, "References"));
      embedPlay();
    }
    if (!readingMode) post({ t: "hello" }, true);
    requestAnimationFrame(frame);
    dismissLoader();
    // tour(name) starts a config.tours entry at its first slide; tour(null) shows every slide again
    function tour(name) {
      const v = name == null ? null : viewFrom({ tour: name });
      if (name != null && !v) throw new Error(`CracktroDeck: unknown or empty tour "${name}"`);
      setView(v);
      if (v) go(firstVis());
    }
    const skinApi = name => {
      if (name === undefined) return skin;
      if (!skinOk(name)) throw new Error(`CracktroDeck: unknown skin "${name}"`);
      setSkin(name);
      return skin;
    };
    /** @type {CracktroDeck.Controller} */
    const controller = {
      slides,
      rows,
      learning: learner,
      list: () =>
        slides.map((s, i) => ({
          index: i,
          id: s.id || "",
          heading: headingText(s),
          group: s.group,
          parent: s.parent?.id ?? null,
          header: !!s.header,
          voice: voiceStatus(i),
        })),
      voiceSync,
      go: (target, options) => go(slideTarget(slides, target), options),
      next,
      prev,
      band,
      current: () => cur,
      setView: mode => setDisplayMode(mode, mode !== undefined, mode !== undefined),
      state: settlement.state,
      whenSettled: settlement.whenSettled,
      step: (direction = 1) => stepSlide(direction < 0 ? -1 : 1),
      tour,
      tours: () => Object.keys(TOURS),
      // read-only: a tour's slide ids in deck order (agents export tours for story/check.mjs --tours)
      tourSlides: name => {
        const set = viewFrom({ tour: name })?.set;
        if (!set) throw new Error(`CracktroDeck: unknown or empty tour "${name}"`);
        return [...set].sort((a, b) => a - b).map(i => slides[i].id || "");
      },
      skin: skinApi,
      skins: () => [...SKIN_NAMES],
      scheme: mode => (mode === undefined ? MODE : setScheme(mode)),
      colorVision: family => (family === undefined ? colorVision : setColorVision(family)),
      font,
      kiosk: on => setKiosk(on ?? !kiosk),
      captions: on => setCap((capPref = on ?? !capOn)),
      voice: on => setVoice((voicePref = (on ?? !voiceOn) && VOICE)),
      sound: on => setSound(on ?? sfx.muted),
      soundState: () => ({ available: sfx !== SILENT, on: sfx !== SILENT && !sfx.muted }),
      motion: on => setMotion(on ?? motionOff),
      motionState: () => ({
        reduced: reducedMotion(),
        animationsOff: motionOff,
        prefersReduced: osReduced.matches,
        source: motionOff ? "deck" : osReduced.matches ? "system" : "none",
      }),
      capture: captureSlide,
      diagnose: () => (diagnoseApi ??= loadDiagnose().catch(e => { diagnoseApi = null; throw e; })),
      announcements: () => stepLog.map(d => ({ ...d, shown: [...d.shown], hidden: [...d.hidden] })),
    };
    DECK = controller;
    if (!EMBED && !PRESENTER) registerWebMcp();
    return controller;

    /** @returns {Promise<CracktroDeck.Diagnostics>} */
    function loadDiagnose() {
      /** @type {CracktroDeck.DiagnoseBridge} */
      const bridge = {
        controller,
        stage,
        theme: () => THEME[slides[cur].group],
        enabled: DIAGNOSE,
        errors: diagErrors,
        site: el => diagSites.get(el) ?? null,
        moduleSource: id => diagModules.get(id) ?? null,
        // A step that never falls through to the next slide: true when the current slide consumed it.
        stepOnly: () => {
          if (parked() || redT || cur < 0) return false;
          settlement.invalidate();
          return !!slides[cur].onNext?.call(slides[cur]);
        },
        pin: t => {
          if (t == null) {
            if (clockPin != null) clockOff = performance.now() - clockPin;
            clockPin = null;
          } else {
            settlement.invalidate();
            clockPin = t;
          }
        },
        clock: now,
        busy: () => !!redT || timedPending(),
        stepCapture,
        stepDescribe,
      };
      const ready = () => /** @type {any} */ (window).CracktroDiagnose.attach(bridge);
      if (/** @type {any} */ (window).CracktroDiagnose) return Promise.resolve(ready());
      return new Promise((resolve, reject) => {
        const s = document.createElement("script");
        s.src = new URL("diagnose.js", RUNTIME_SRC || location.href).href;
        s.onload = () => (/** @type {any} */ (window).CracktroDiagnose ? resolve(ready()) : reject(new Error("CracktroDeck: diagnose.js did not load")));
        s.onerror = () => reject(new Error(`CracktroDeck: could not load ${s.src}`));
        document.head.append(s);
      });
    }

    function registerWebMcp() {
      /** @typedef {{
       * name: string,
       * description: string,
       * inputSchema: Record<string, unknown>,
       * annotations?: { readOnlyHint?: boolean, untrustedContentHint?: boolean },
       * execute(input: Record<string, unknown>, context?: { signal: AbortSignal }): unknown
       * }} WebMcpTool */
      const modelContext = /** @type {Document & { modelContext?: {
       * registerTool(tool: WebMcpTool, options: { signal: AbortSignal }): Promise<void>,
       * waitForToolsUntil?(ready: Promise<unknown>): void
       * } }} */ (document).modelContext;
      if (typeof modelContext?.registerTool !== "function") return;
      webMcpRegistration?.abort();
      const registration = webMcpRegistration = new AbortController();
      const schema = (properties = {}, required = []) => ({ type: "object", properties, required, additionalProperties: false });
      const state = () => ({
        ...controller.state(),
        mode: controller.setView(),
        tour: view?.tour ?? null,
        customView: !!view && !view.tour,
        captions: capOn,
        kiosk: !!kiosk,
      });
      /** @param {AbortSignal} [signal] */
      const checkDeck = signal => {
        signal?.throwIfAborted();
        if (registration.signal.aborted) throw new Error("This Cracktro deck is no longer active.");
        if (pdfRun || vidRun) throw new Error("Wait for the Cracktro export to finish.");
      };
      let changing = false;
      /** @param {() => { stepConsumed: boolean } | void} action @param {AbortSignal} [signal] */
      const change = async (action, signal) => {
        checkDeck(signal);
        if (lobby || wizOpen() || phone.isOpen() || document.querySelector("dialog[open]"))
          throw new Error("Close the open Cracktro dialog before changing the deck.");
        if (changing || redT) throw new Error("Wait for the current Cracktro transition to finish.");
        changing = true;
        try {
          const details = action();
          await controller.whenSettled();
          signal?.throwIfAborted();
          return { ...state(), ...details };
        } finally {
          changing = false;
        }
      };
      /** @type {WebMcpTool[]} */
      const tools = [
        {
          name: "cracktro_list_slides",
          description: "List all Cracktro slides with stable IDs, headings, and whether they belong to the current view. Also list the available named tours and their slide IDs.",
          inputSchema: schema(),
          annotations: { readOnlyHint: true },
          execute: () => ({
            slides: controller.list().map(({ index, id, heading, group, parent, header }) =>
              ({ index, id, heading, group, parent, header, inView: vis(index) })),
            tours: controller.tours().flatMap(name => {
              const tour = viewFrom({ tour: name });
              return tour ? [{ name, title: tour.title, slideIds: controller.tourSlides(name) }] : [];
            }),
          }),
        },
        {
          name: "cracktro_get_state",
          description: "Read the current Cracktro slide ID, index, step progress, transition status, display mode, tour, captions, and kiosk mode.",
          inputSchema: schema(),
          annotations: { readOnlyHint: true },
          execute: state,
        },
        {
          name: "cracktro_snap_slide",
          description: "Return a PNG image of the current stage slide at its settled reveal step, without navigating, finishing its build, or capturing browser chrome or speaker notes.",
          inputSchema: schema(),
          annotations: { readOnlyHint: true },
          execute: async (_, context) => {
            const checkSnapshot = () => {
              checkDeck(context?.signal);
              if (readingMode) throw new Error("Switch to stage mode to capture a slide image.");
            };
            checkSnapshot();
            const lib = await loadSlideRenderer();
            const { index, id, revision } = await controller.whenSettled();
            checkSnapshot();
            const scale = Math.min(1, 1280 / Math.max(W, H));
            const out = /** @type {HTMLCanvasElement} */ (h("canvas", {
              width: Math.max(1, Math.round(W * scale)), height: Math.max(1, Math.round(H * scale)),
            }));
            try {
              await paintSlideFrame(lib, slides[index], out);
              checkSnapshot();
              const after = controller.state();
              if (after.revision !== revision || !after.settled)
                throw new Error("The Cracktro slide changed during capture. Try again when it is settled.");
              const png = out.toDataURL("image/png");
              if (png === "data:,") throw new Error("Could not encode the Cracktro slide as PNG.");
              return { content: [
                { type: "text", text: `Cracktro slide #${id} (${out.width}x${out.height})` },
                { type: "image", mimeType: "image/png", data: png.slice("data:image/png;base64,".length) },
              ] };
            } finally {
              out.width = out.height = 0;
            }
          },
        },
        {
          name: "cracktro_navigate",
          description: "Control the current deck. Next and previous skip in-slide steps. Step forward/backward behaves like the stage arrow keys: it consumes a step or moves to the adjacent slide. Jump uses a stable slide ID and can leave the current tour.",
          inputSchema: schema({
            action: { type: "string", enum: ["next", "previous", "step_forward", "step_backward", "jump"] },
            slideId: { type: "string", description: "Required for jump only. Use an ID from cracktro_list_slides, without the #." },
          }, ["action"]),
          execute: ({ action, slideId }, context) => change(() => {
            if (action === "jump") {
              if (typeof slideId !== "string" || !slideId) throw new Error("Jump requires a Cracktro slide ID.");
              const index = slides.findIndex(slide => slide.id === slideId);
              if (index < 0) throw new Error(`Unknown Cracktro slide ID: ${slideId}`);
              if (readingMode) readGo(index);
              else controller.go(index);
            } else {
              if (slideId !== undefined) throw new Error("Only jump accepts a slide ID.");
              if (action === "step_forward" || action === "step_backward") {
                if (readingMode) throw new Error("In-slide steps are only available in stage mode.");
                return { stepConsumed: controller.step(action === "step_forward" ? 1 : -1) };
              }
              if (action !== "next" && action !== "previous") throw new Error("Choose a valid Cracktro navigation action.");
              const forward = action === "next";
              if (readingMode) readGo(readOrder[readAt + (forward ? 1 : -1)]);
              else (forward ? controller.next : controller.prev)();
            }
          }, context?.signal),
        },
        {
          name: "cracktro_set_tour",
          description: "Start a named Cracktro tour at its first slide, or clear the filter with null to show the full deck.",
          inputSchema: schema({ name: { type: ["string", "null"] } }, ["name"]),
          execute: ({ name }, context) => change(() => {
            if (name === null) controller.tour(null);
            else if (typeof name === "string" && name) controller.tour(name);
            else throw new Error("Supply a Cracktro tour name or null.");
          }, context?.signal),
        },
        {
          name: "cracktro_set_mode",
          description: "Switch between the animated stage and the accessible reading view for this page without saving a preference.",
          inputSchema: schema({ mode: { type: "string", enum: ["stage", "reading"] } }, ["mode"]),
          execute: ({ mode }, context) => change(() => {
            if (mode !== "stage" && mode !== "reading") throw new Error("Cracktro mode must be stage or reading.");
            setDisplayMode(mode, false, true);
          }, context?.signal),
        },
        {
          name: "cracktro_set_captions",
          description: "Enable or disable stage captions. Enabling captions starts auto-advancing kiosk playback; disabling captions leaves kiosk playback running. Reading view already includes any authored captions.",
          inputSchema: schema({ enabled: { type: "boolean" } }, ["enabled"]),
          execute: ({ enabled }, context) => change(() => {
            if (typeof enabled !== "boolean") throw new Error("Caption enabled must be a boolean.");
            if (enabled && readingMode) throw new Error("Switch to stage mode to enable stage captions.");
            controller.captions(enabled);
          }, context?.signal),
        },
      ];
      /** @param {WebMcpTool[]} list */
      const register = list => Promise.all(list.map(async tool => {
        try {
          await modelContext.registerTool({ ...tool, annotations: { ...tool.annotations, untrustedContentHint: true } }, { signal: registration.signal });
        } catch (error) {
          if (!registration.signal.aborted) console.warn(`CracktroDeck: could not register WebMCP tool "${tool.name}"`, error);
        }
      }));
      modelContext.waitForToolsUntil?.(register(tools));
    }
  }

  window.CracktroDeck = { h: deckElement, s: svgElement, skins: BUILTIN_SKINS, letters, resetIndex, kbd, keys, head, card, image, ansi, reveal, stepper, evidence, explain, math, phone, slide, lazyEngine, registerWorker, registerToolbarButton, create, synth, uiSound, interactiveFrame, load, deck: () => DECK, font, reducedMotion, now, animationLoops, embed: EMBED, presenter: PRESENTER, aw, fuzzy: Object.freeze({ bounds: fuzzyBounds, score: fuzzyScore }), release: RELEASE && Object.freeze({ ...RELEASE }) };
})();
