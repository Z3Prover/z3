// Cracktro presentation-aware diagnostics: addressable animation sub-steps, deterministic seeking and structured,
// causal rendering diagnostics for agents. Loaded on demand by CracktroDeck.deck().diagnose() (never by a normal
// presentation); verify/diagnose.mjs drives it. See ../diagnose.md for the address format and finding categories.
//
// Determinism: diagnose.js pins the runtime's slide clock (now() and tick()) and pauses every Web Animation (CSS
// animations, CSS transitions and element.animate()) inside the slide, then visits pinned times in a fixed order.
// An animation's local time is always "pinned time - pinned time it was first seen", so the same address produces the
// same rendered state on any machine, regardless of wall-clock time.
(() => {
  const root = /** @type {any} */ (typeof window !== "undefined" ? window : globalThis);
  // ---------- addresses ----------
  // <slide>            the whole slide (timeline, scan)
  // <slide>@<k>        step k settled (step 0 is the entrance; k is the number of consumed → presses)
  // <slide>@<k>.<j>    sub-step j of step k: the j-th animation boundary (0 is the trigger instant)
  // <slide>@<k>+<ms>   ms milliseconds after step k's trigger
  const ADDRESS = /^#?([^@\s]+)(?:@(\d+)(?:\.(\d+)|\+(\d+(?:\.\d+)?))?)?$/;
  /** @param {string} text */
  function parseAddress(text) {
    const m = ADDRESS.exec(String(text ?? "").trim());
    if (!m) throw new Error(`Bad address "${text}": use <slide>, <slide>@<step>, <slide>@<step>.<substep> or <slide>@<step>+<ms>`);
    return { slide: m[1], step: m[2] == null ? null : +m[2], sub: m[3] == null ? null : +m[3], ms: m[4] == null ? null : +m[4] };
  }
  /** @param {{slide: string, step?: number | null, sub?: number | null, ms?: number | null}} a */
  function formatAddress(a) {
    if (a.step == null) return a.slide;
    return `${a.slide}@${a.step}${a.sub != null ? `.${a.sub}` : a.ms != null ? `+${Math.round(a.ms)}` : ""}`;
  }

  const round = (/** @type {number} */ n) => Math.round(n);
  const r1 = (/** @type {number} */ n) => Math.round(n * 10) / 10;
  const r2 = (/** @type {number} */ n) => Math.round(n * 100) / 100;
  // classes the runtime or slide code commonly toggles: never part of an element id, which must not change by step
  const STATE_CLASS = /^(cr-|is-|has-)|^(active|leaving|fadeout|on|off|lit|in|out|show|shown|hide|hidden|visible|open|done|current|previous|future|next|prev|up-in|up-out|down-in|down-out|run|running|play|playing|go|ready)$/;
  const GEOMETRY = /^(transform|translate|rotate|scale|left|top|right|bottom|inset|margin|width|height|offset|x|y|cx|cy|d|clip|clipPath|clip-path)/;

  /** @param {any} bridge */
  function attach(bridge) {
    const deck = bridge.controller, stage = /** @type {HTMLElement} */ (bridge.stage);
    const P0 = 100000; // the pinned clock at a slide's entrance: an arbitrary fixed origin
    /** @type {Map<Animation, {created: number}>} */
    const tracked = new Map();
    /** @type {{index: number, step: number, T: number, pin: number, visits: number[], settled: boolean} | null} */
    let pos = null;
    /** @type {Map<string, Promise<string | null>>} */
    const texts = new Map();

    // ---------- clock, frames and animations ----------
    const frame = () => new Promise(res => {
      const t = setTimeout(res, 100);
      requestAnimationFrame(() => { clearTimeout(t); res(undefined); });
    });
    const frames = async (/** @type {number} */ n = 2) => { for (let i = 0; i < n; i++) await frame(); };
    const slideOf = (/** @type {number} */ i) => deck.slides[i];
    const slideEl = () => /** @type {HTMLElement} */ (slideOf(deck.current()).el);
    /** Errors that belong to the current slide: its failed resources plus deck-wide exceptions. */
    const slideErrors = () => bridge.errors.filter((/** @type {any} */ e) => !e.element || slideEl().contains(e.element));
    const animTarget = (/** @type {Animation} */ a) => /** @type {any} */ (a.effect)?.target ?? null;
    const isCss = (/** @type {Animation} */ a) => (typeof CSSAnimation !== "undefined" && a instanceof CSSAnimation) || (typeof CSSTransition !== "undefined" && a instanceof CSSTransition);
    const pinned = () => (pos ? pos.pin : P0);
    // Track every animation inside the current slide: pause it and hold it at the pinned clock.
    const collect = () => {
      const el = slideEl();
      let fresh = 0;
      for (const a of document.getAnimations()) {
        if (tracked.has(a)) continue;
        const t = animTarget(a);
        if (!t || !el.contains(t)) continue;
        tracked.set(a, { created: pinned() });
        fresh++;
        a.pause();
        a.currentTime = 0;
      }
      return fresh;
    };
    const applyTime = () => {
      const pin = pinned();
      for (const [a, info] of tracked) {
        // a CSS animation whose name or transition went away is idle; seeking it would revive it
        if (a.playState === "idle") { tracked.delete(a); continue; }
        a.pause();
        a.currentTime = Math.max(0, pin - info.created);
      }
    };
    const visit = async (/** @type {number} */ pin) => {
      if (!pos) throw new Error("No diagnostic position");
      collect();
      pos.pin = pin;
      bridge.pin(pin);
      applyTime();
      // animationend/transitionend handlers and tick() may start more animations: hold those at this instant too
      for (let i = 0; i < 6; i++) {
        await frames(2);
        if (!collect()) break;
      }
      applyTime();
    };
    const timing = (/** @type {Animation} */ a) => {
      const info = tracked.get(a);
      const t = /** @type {any} */ (a.effect)?.getComputedTiming?.() ?? {};
      const delay = /** @type {number} */ (a.effect?.getTiming().delay) || 0;
      const active = typeof t.activeDuration === "number" ? t.activeDuration : 0;
      const created = info ? info.created : pinned();
      return { start: created + delay, end: Number.isFinite(t.endTime) ? created + t.endTime : Infinity, activeEnd: created + delay + active, infinite: !Number.isFinite(t.endTime), progress: t.progress, localTime: t.localTime };
    };
    const phase = (/** @type {Animation} */ a) => {
      const { start, activeEnd } = timing(a), pin = pinned();
      return pin < start ? "before" : pin < activeEnd ? "active" : "after";
    };
    const animName = (/** @type {any} */ a) => a.animationName || (a.transitionProperty ? `transition:${a.transitionProperty}` : a.id || "animate()");
    const animProps = (/** @type {Animation} */ a) => {
      const ta = /** @type {any} */ (a);
      if (ta.transitionProperty) return [ta.transitionProperty];
      const set = new Set();
      try {
        for (const k of /** @type {any} */ (a.effect).getKeyframes()) for (const p of Object.keys(k)) if (!/^(offset|computedOffset|easing|composite)$/.test(p)) set.add(p);
      } catch {}
      return [...set];
    };
    // the finite animations that still have a boundary (start or end) after the pinned clock
    const nextBoundary = () => {
      const pin = pinned();
      let next = Infinity;
      for (const a of tracked.keys()) {
        if (a.playState === "idle") continue;
        const { start, end, infinite } = timing(a);
        if (infinite) { if (start > pin + 0.5) next = Math.min(next, start); continue; }
        for (const b of [start, end]) if (b > pin + 0.5) next = Math.min(next, b);
      }
      const rem = Number(slideOf(deck.current()).remaining?.() || 0);
      if (Number.isFinite(rem) && rem > 0) next = Math.min(next, pin + rem);
      return next;
    };
    const MAX_VISITS = 200;
    // Walk the step's timeline boundary by boundary: until settled, or until `stop` ms after the trigger.
    const explore = async (/** @type {{stop?: number, sub?: number, onVisit?: (rel: number, j: number) => Promise<void> | void, samples?: number}} */ o = {}) => {
      if (!pos) throw new Error("No diagnostic position");
      const p = pos;
      if (o.onVisit) await o.onVisit(0, 0);
      while (p.visits.length < MAX_VISITS) {
        if (o.sub != null && p.visits.length - 1 >= o.sub) return true;
        const next = nextBoundary();
        if (!Number.isFinite(next)) { p.settled = true; break; }
        const rel = next - p.T;
        if (o.stop != null && rel > o.stop) break;
        if (o.onVisit && o.samples) {
          const last = p.pin;
          for (let i = 1; i <= o.samples; i++) {
            const at = last + ((next - last) * i) / (o.samples + 1);
            if (at - last < 8) continue;
            await visit(at);
            await o.onVisit(at - p.T, -1);
          }
        }
        await visit(next);
        p.visits.push(rel);
        if (o.onVisit) await o.onVisit(rel, p.visits.length - 1);
      }
      if (o.sub != null) return p.visits.length - 1 >= o.sub;
      if (o.stop != null && pos.pin - p.T < o.stop) { await visit(p.T + o.stop); p.settled = false; }
      return true;
    };

    // ---------- seeking ----------
    const findSlide = (/** @type {string | number} */ ref) => {
      const list = deck.slides;
      const i = typeof ref === "number" || /^\d+$/.test(String(ref)) && !list.some((/** @type {any} */ s) => s.id === String(ref)) ? +ref : list.findIndex((/** @type {any} */ s) => s.id === String(ref).replace(/^#/, ""));
      if (!(i >= 0 && i < list.length)) throw new Error(`Unknown slide "${ref}"; run the list command for slide ids`);
      return i;
    };
    const settleReal = async (/** @type {number} */ ms = 8000) => {
      await Promise.race([deck.whenSettled(), new Promise(r => setTimeout(r, ms))]);
      for (let i = 0; i < 20 && stage.querySelector(".slide.leaving"); i++) await new Promise(r => setTimeout(r, 50));
    };
    const release = async () => {
      bridge.pin(null);
      for (const a of tracked.keys()) if (a.playState !== "idle") a.play();
      tracked.clear();
      pos = null;
    };
    // Restart the slide at pinned P0 from its settled entrance state, so history cannot leak into the result.
    const enter = async (/** @type {number} */ index) => {
      if (deck.current() !== index || pos?.index !== index) {
        await release();
        deck.kiosk?.(false);
        deck.voice?.(false);
        deck.captions?.(false);
        if (deck.motion() !== true) deck.motion(true);
        if (deck.current() !== index) { deck.go(index); await settleReal(); }
        if (deck.current() !== index) throw new Error(`Could not navigate to slide ${index}`);
      }
      for (const a of tracked.keys()) if (!isCss(a)) a.cancel();
      tracked.clear();
      pos = { index, step: 0, T: P0, pin: P0, visits: [0], settled: false };
      bridge.pin(P0);
      deck.go(index, { restart: true });
      collect();
      await explore();
      // the canonical start: restart again from the settled entrance, so every seek sees identical transitions
      for (const a of tracked.keys()) if (!isCss(a)) a.cancel();
      tracked.clear();
      pos = { index, step: 0, T: P0, pin: P0, visits: [0], settled: false };
      bridge.pin(P0);
      deck.go(index, { restart: true });
      collect();
      applyTime();
      await frames(2);
      collect();
    };
    /** @param {string} address */
    const seek = async address => {
      const a = parseAddress(address);
      const index = findSlide(a.slide);
      const step = a.step ?? 0;
      await enter(index);
      const p = /** @type {NonNullable<typeof pos>} */ (pos);
      for (let k = 1; k <= step; k++) {
        await explore();
        if (!bridge.stepOnly()) {
          await release();
          throw new Error(`Slide "${slideOf(index).id}" has ${k - 1} step(s); ${formatAddress({ slide: a.slide, step })} does not exist`);
        }
        p.step = k;
        p.T = p.pin;
        p.visits = [0];
        p.settled = false;
        collect();
        applyTime();
        await frames(2);
        collect();
      }
      if (a.sub != null) {
        if (!(await explore({ sub: a.sub }))) throw new Error(`Step ${step} of "${slideOf(index).id}" has ${p.visits.length} sub-step(s) (0..${p.visits.length - 1}); .${a.sub} does not exist`);
      } else if (a.ms != null) await explore({ stop: a.ms });
      else await explore();
      return here();
    };
    const here = () => {
      const p = /** @type {NonNullable<typeof pos>} */ (pos);
      const s = slideOf(p.index);
      const rel = p.pin - p.T;
      const j = p.visits.findIndex(v => Math.abs(v - rel) < 0.5);
      return { address: formatAddress({ slide: s.id, step: p.step, ...(j >= 0 ? { sub: j } : { ms: rel }) }), slide: s.id, index: p.index, step: p.step, t: round(rel), settled: p.settled && j === p.visits.length - 1 };
    };

    // ---------- element identity ----------
    const ownClass = (/** @type {Element} */ el) => (el.getAttribute("class") || "").split(/\s+/).find(c => c && !STATE_CLASS.test(c));
    const idCache = new WeakMap();
    /** A stable path from the slide: the same element gets the same id at every step. */
    const eid = (/** @type {Element} */ el) => {
      const sl = slideEl();
      if (el === sl) return ":slide";
      const cached = idCache.get(el);
      if (cached && cached[0] === sl) return cached[1];
      const parts = [];
      for (let n = /** @type {Element | null} */ (el); n && n !== sl && n !== stage; n = n.parentElement) {
        const named = n.getAttribute("data-cracktro-id");
        if (named) { parts.unshift(`[data-cracktro-id="${named}"]`); break; }
        if (n.id && !/^\d/.test(n.id)) { parts.unshift(`#${CSS.escape(n.id)}`); break; }
        const c = ownClass(n);
        let part = n.localName + (c ? `.${CSS.escape(c)}` : "");
        const peers = n.parentElement ? [...n.parentElement.children].filter(x => x.localName === n.localName) : [];
        if (peers.length > 1) part += `:nth-of-type(${peers.indexOf(n) + 1})`;
        parts.unshift(part);
      }
      const id = parts.join(">");
      idCache.set(el, [sl, id]);
      return id;
    };
    /** @param {string} target an element id, a CSS selector inside the slide, or text=<words> */
    const resolve = target => {
      const sl = slideEl();
      if (!target || target === ":slide") return sl;
      if (target.startsWith("text=")) {
        const want = target.slice(5).toLowerCase();
        let best = null;
        for (const el of sl.querySelectorAll("*")) if ((el.textContent || "").toLowerCase().includes(want)) best = el;
        if (!best) throw new Error(`No element in the slide contains text "${target.slice(5)}"`);
        return best;
      }
      let el = null;
      try {
        const rel = target.startsWith("#") || target.startsWith("[") ? target.split(">").map((p, i) => (i ? `:scope>${p}` : p)) : null;
        el = rel ? null : sl.querySelector(`:scope>${target}`);
      } catch {}
      if (!el) {
        // ids that start at an #id or [data-cracktro-id] anchor
        const parts = target.split(">");
        try {
          el = sl.querySelector(parts.length > 1 ? `${parts[0]}${parts.slice(1).map(p => `>${p}`).join("")}` : target);
        } catch (e) {
          throw new Error(`Bad element "${target}": ${/** @type {Error} */ (e).message}`);
        }
      }
      if (!el) throw new Error(`No element "${target}" in slide "${slideOf(deck.current()).id}"; use an id from snapshot`);
      return el;
    };

    // ---------- source locations ----------
    const base = location.href.replace(/[?#].*$/, "").replace(/[^/]*$/, "");
    const rel = (/** @type {string} */ url) => (url.startsWith(base) ? url.slice(base.length) : url);
    const site = (/** @type {Element} */ el) => {
      for (let n = /** @type {Element | null} */ (el), d = 0; n && n !== stage; n = n.parentElement, d++) {
        const s = bridge.site(n);
        if (s) return d ? `${rel(s)} (via ancestor)` : rel(s);
      }
      const m = bridge.moduleSource(slideOf(deck.current()).id);
      return m ? rel(m) : null;
    };
    const fetchText = (/** @type {string} */ url) => {
      if (!texts.has(url)) texts.set(url, fetch(url).then(r => (r.ok ? r.text() : null)).catch(() => null));
      return /** @type {Promise<string | null>} */ (texts.get(url));
    };
    const sourceFiles = () => {
      const list = [];
      const m = bridge.moduleSource(slideOf(deck.current()).id);
      if (m) list.push(m);
      for (const s of document.querySelectorAll("script[src]")) {
        const src = /** @type {HTMLScriptElement} */ (s).src;
        if (!/\/(runtime|diagnose|debug|pdf)\.js(\?|$)/.test(src) && !list.includes(src)) list.push(src);
      }
      for (const l of document.querySelectorAll('link[rel="stylesheet"]')) list.push(/** @type {HTMLLinkElement} */ (l).href);
      return list;
    };
    /** Where some CSS text (a selector or @keyframes) is written: file:line, or null. */
    const locate = async (/** @type {string} */ needle) => {
      for (const url of sourceFiles()) {
        const text = await fetchText(url);
        if (!text) continue;
        const at = text.indexOf(needle);
        if (at >= 0) return `${rel(url)}:${text.slice(0, at).split("\n").length}`;
      }
      return null;
    };
    /** The last stylesheet rule that matches el and sets prop (document order approximates the cascade). */
    const ruleFor = (/** @type {Element} */ el, /** @type {string} */ prop) => {
      const inline = /** @type {HTMLElement} */ (el).style?.getPropertyValue(prop);
      if (inline) return { selector: "style attribute", value: inline, inline: true };
      let found = null;
      const walk = (/** @type {CSSRuleList} */ rules) => {
        for (const r of rules) {
          const rr = /** @type {any} */ (r);
          if (rr.cssRules && !(rr instanceof CSSStyleRule)) { if (!rr.media || matchMedia(rr.media.mediaText).matches) walk(rr.cssRules); continue; }
          if (!(rr instanceof CSSStyleRule)) continue;
          const v = rr.style.getPropertyValue(prop);
          if (!v) continue;
          try { if (el.matches(rr.selectorText)) found = { selector: rr.selectorText, value: v }; } catch {}
        }
      };
      for (const sheet of document.styleSheets) {
        try { walk(sheet.cssRules); } catch {}
      }
      return found;
    };
    const keyframesSource = (/** @type {string} */ name) => locate(`@keyframes ${name}`);
    const selectorSource = async (/** @type {string} */ selector) => (await locate(selector)) ?? (await locate(selector.split(/\s*,\s*/).pop()?.trim() || selector));

    // ---------- geometry and paint ----------
    const style = (/** @type {Element} */ el) => getComputedStyle(el);
    const stageBox = () => {
      const r = stage.getBoundingClientRect();
      return { r, w: stage.offsetWidth, h: stage.offsetHeight, sx: r.width / stage.offsetWidth || 1, sy: r.height / stage.offsetHeight || 1 };
    };
    /** @param {{left: number, top: number, right: number, bottom: number}} r @param {ReturnType<typeof stageBox>} sb */
    const toStage = (r, sb) => ({ left: (r.left - sb.r.left) / sb.sx, top: (r.top - sb.r.top) / sb.sy, right: (r.right - sb.r.left) / sb.sx, bottom: (r.bottom - sb.r.top) / sb.sy });
    const boxArr = (/** @type {{left: number, top: number, right: number, bottom: number}} */ b) => [round(b.left), round(b.top), round(b.right - b.left), round(b.bottom - b.top)];
    const transparent = (/** @type {string} */ c) => !c || c === "transparent" || /^rgba\([^)]*,\s*0(?:\.0+)?\s*\)$/.test(c) || /\/\s*0(?:\.0+)?\s*\)$/.test(c);
    const ownText = (/** @type {Element} */ el) => {
      let t = "";
      for (const n of el.childNodes) if (n.nodeType === 3) t += n.textContent;
      return t.replace(/\s+/g, " ").trim();
    };
    const textRect = (/** @type {Element} */ el) => {
      let box = null;
      for (const n of el.childNodes) {
        if (n.nodeType !== 3 || !n.textContent?.trim()) continue;
        const range = document.createRange();
        range.selectNodeContents(n);
        for (const r of range.getClientRects()) {
          if (!(r.width > 0 && r.height > 0)) continue;
          box = box ? { left: Math.min(box.left, r.left), top: Math.min(box.top, r.top), right: Math.max(box.right, r.right), bottom: Math.max(box.bottom, r.bottom) } : { left: r.left, top: r.top, right: r.right, bottom: r.bottom };
        }
      }
      return box;
    };
    /** @type {CanvasRenderingContext2D | null | undefined} */
    let inkContext;
    // Range includes the font's ascent/descent whitespace, not just ink. Tight headings can share that whitespace.
    const textInkRect = (/** @type {Element} */ el, /** @type {{left: number, top: number, right: number, bottom: number}} */ raw) => {
      if (inkContext === undefined) inkContext = document.createElement("canvas").getContext("2d");
      if (!inkContext || el instanceof SVGElement) return raw;
      const s = style(el), nodes = [...el.childNodes].filter(n => n.nodeType === 3 && n.textContent?.trim());
      if (s.writingMode !== "horizontal-tb" || nodes.length !== 1 || s.textTransform !== "none") return raw;
      const range = document.createRange();
      range.selectNodeContents(nodes[0]);
      if (range.getClientRects().length !== 1) return raw;
      // Only axis-aligned HTML text has a single vertical baseline in its screen-space rectangle.
      for (let a = el; a; a = a.parentElement) {
        const cs = style(a);
        if (cs.rotate !== "none" || cs.scale !== "none" || cs.perspective !== "none") return raw;
        if (cs.transform !== "none") {
          const m = new DOMMatrixReadOnly(cs.transform);
          if (!m.is2D || m.b || m.c || m.a <= 0 || m.d <= 0) return raw;
        }
      }
      inkContext.font = `${s.fontStyle} ${s.fontWeight} ${s.fontSize} ${s.fontFamily}`;
      const m = inkContext.measureText(nodes[0].textContent || "");
      const height = m.fontBoundingBoxAscent + m.fontBoundingBoxDescent;
      if (!(height > 0) || !(m.actualBoundingBoxAscent + m.actualBoundingBoxDescent > 0)) return raw;
      const scale = (raw.bottom - raw.top) / height;
      // Keep a small ink fringe for antialiasing and font-axis differences; never expand beyond the original range.
      const fringe = parseFloat(s.fontSize) * 0.05;
      return {
        ...raw,
        top: raw.top + Math.max(0, m.fontBoundingBoxAscent - m.actualBoundingBoxAscent - fringe) * scale,
        bottom: raw.bottom - Math.max(0, m.fontBoundingBoxDescent - m.actualBoundingBoxDescent - fringe) * scale,
      };
    };
    const MEDIA = /^(img|svg|canvas|video|iframe|picture|object|embed)$/;
    const painted = (/** @type {Element} */ el, /** @type {CSSStyleDeclaration} */ s) =>
      !transparent(s.backgroundColor) || s.backgroundImage !== "none" || ["Top", "Right", "Bottom", "Left"].some(e => parseFloat(/** @type {any} */ (s)[`border${e}Width`]) > 0 && /** @type {any} */ (s)[`border${e}Style`] !== "none");
    const salient = (/** @type {Element} */ el, /** @type {CSSStyleDeclaration} */ s) => !!ownText(el) || MEDIA.test(el.localName) && !(el.localName === "svg" && el.parentElement?.closest("svg")) || painted(el, s);
    const ignored = (/** @type {Element} */ el, /** @type {string} */ what) => !!el.closest(`[data-cracktro-${what}="ignore"]`);
    const containingBlock = (/** @type {Element} */ el) => {
      const position = style(el).position;
      if (position !== "absolute" && position !== "fixed") return null;
      for (let a = el.parentElement; a; a = a.parentElement) {
        const s = style(a);
        if ([s.transform, s.perspective, s.filter, s.translate, s.rotate, s.scale].some(v => v && v !== "none") || /\b(layout|paint|strict|content)\b/.test(s.contain) || (position === "absolute" && s.position !== "static")) return a;
      }
      return null;
    };
    const escapes = (/** @type {Element} */ el, /** @type {Element} */ ancestor) => {
      for (let n = /** @type {Element | null} */ (el); n && n !== ancestor; n = n.parentElement) {
        if (!/^(absolute|fixed)$/.test(style(n).position)) continue;
        const block = containingBlock(n);
        if (!block || !ancestor.contains(block)) return true;
      }
      return false;
    };
    const clips = (/** @type {CSSStyleDeclaration} */ s) => ({ x: /^(hidden|clip|auto|scroll)$/.test(s.overflowX), y: /^(hidden|clip|auto|scroll)$/.test(s.overflowY), shape: s.clipPath !== "none" || s.clip !== "auto" });
    /** The visible part of rect after ancestor clipping, and the ancestor that cut the most. */
    const clipRect = (/** @type {Element} */ el, /** @type {{left: number, top: number, right: number, bottom: number}} */ rect) => {
      const out = { left: rect.left, top: rect.top, right: rect.right, bottom: rect.bottom };
      let by = null, lost = 0;
      const sl = slideEl();
      for (let a = el.parentElement; a && a !== stage; a = a.parentElement) {
        const s = style(a), c = clips(s);
        if (!c.x && !c.y && !c.shape) { if (a === sl) break; continue; }
        if (escapes(el, a) && !c.shape) { if (a === sl) break; continue; }
        const b = a.getBoundingClientRect(), before = Math.max(0, out.right - out.left) * Math.max(0, out.bottom - out.top);
        if (c.x || c.shape) { out.left = Math.max(out.left, b.left); out.right = Math.min(out.right, b.right); }
        if (c.y || c.shape) { out.top = Math.max(out.top, b.top); out.bottom = Math.min(out.bottom, b.bottom); }
        const after = Math.max(0, out.right - out.left) * Math.max(0, out.bottom - out.top);
        if (before - after > lost) { lost = before - after; by = a; }
        if (a === sl) break;
      }
      return { rect: out, by, empty: out.right - out.left < 1 || out.bottom - out.top < 1 };
    };
    const rgba = (/** @type {string} */ c) => {
      const m = /rgba?\(([^)]+)\)/.exec(c), modern = /^color\(\s*srgb\s+([^)]+)\)$/.exec(c);
      const source = (m ?? modern)?.[1];
      if (!source) return null;
      const p = source.split(/[\s,/]+/).filter(Boolean).map(Number);
      return p.length >= 3 ? [p[0] * (modern ? 255 : 1), p[1] * (modern ? 255 : 1), p[2] * (modern ? 255 : 1), p[3] ?? 1] : null;
    };
    /** Composite a pixel over a background, then apply the group's opacity. */
    const over = (/** @type {number[]} */ pixel, /** @type {number[]} */ bg, opacity = 1) => {
      const a = pixel[3], b = (1 - a) * (bg[3] ?? 1), alpha = a + b;
      if (!alpha) return [0, 0, 0, 0];
      return [...pixel.slice(0, 3).map((v, i) => (v * a + bg[i] * b) / alpha), alpha * opacity];
    };
    // Use the resolved band, not a canvas frame still easing from the previous slide.
    /** @returns {number[][]} */
    const bandColors = () => {
      const { base, grid, pattern } = bridge.theme();
      if (pattern === "none") return [base];
      const [r, g, b, minor, major] = grid;
      // Match the renderer's heavier dot/cross ink and both strokes at grid intersections.
      const alphas = new Set(pattern === "dots" || pattern === "cross" ?
        [Math.min(1, minor * 4), Math.min(1, major * 2.5)] : [minor, major]);
      if (pattern === "grid") {
        for (const a of [minor, major]) for (const b of [minor, major]) alphas.add(a + b * (1 - a));
      }
      const colors = [base];
      for (const a of alphas) if (a > 0) colors.push(over([r, g, b, a], base));
      return colors;
    };
    const textSurface = (/** @type {Element} */ el, /** @type {Element} */ sl, /** @type {number[][]} */ colors) => {
      const cs = style(el), svg = el instanceof SVGTextContentElement;
      let ink = rgba(svg ? cs.fill : cs.color);
      if (ink && svg) ink[3] *= Number(cs.fillOpacity);
      if (ink && ink[3] < 0.05) ink = null;
      let surface = [0, 0, 0, 0], decorated = false;
      for (let n = el; n && n !== stage; n = n.parentElement) {
        const s = style(n);
        const bg = rgba(s.backgroundColor) ?? [0, 0, 0, 0];
        const layer = bg[3];
        // Compare the same stack with and without a glyph. Opacity dims the whole subtree, including its panels.
        const opacity = Number(s.opacity);
        if (layer || opacity !== 1) {
          surface = over(surface, bg, opacity);
          if (ink) ink = over(ink, bg, opacity);
        }
        const border = ["Top", "Right", "Bottom", "Left"].some(side =>
          parseFloat(/** @type {any} */ (s)[`border${side}Width`]) > 0 &&
          /** @type {any} */ (s)[`border${side}Style`] !== "none" &&
          !transparent(/** @type {any} */ (s)[`border${side}Color`]));
        decorated ||= layer > 0 || s.backgroundImage !== "none" || border ||
          ["TopLeft", "TopRight", "BottomRight", "BottomLeft"].some(corner => parseFloat(/** @type {any} */ (s)[`border${corner}Radius`]) > 0);
        if (n === sl) break;
      }
      const contrast = ink && Math.min(...colors.map(c => ratio(over(ink, c), over(surface, c))));
      return { alpha: surface[3], decorated, contrast };
    };
    const opacityToSlide = (/** @type {Element} */ el, /** @type {Element} */ sl) => {
      let opacity = 1;
      for (let n = el; n && n !== stage; n = n.parentElement) {
        opacity *= Number(style(n).opacity);
        if (n === sl) break;
      }
      return opacity;
    };
    const svgPainted = (/** @type {Element} */ el, /** @type {Element} */ sl) => {
      const s = style(el);
      if (s.display === "none" || s.visibility === "hidden" || opacityToSlide(el, sl) < 0.05) return false;
      const fill = rgba(s.fill), stroke = rgba(s.stroke);
      return s.fill !== "none" && (fill?.[3] ?? 1) * Number(s.fillOpacity) > 0.05 ||
        s.stroke !== "none" && (stroke?.[3] ?? 1) * Number(s.strokeOpacity) > 0.05;
    };
    const svgFillAlpha = (/** @type {Element} */ el, /** @type {Element} */ sl) => {
      const s = style(el), fill = rgba(s.fill);
      return s.fill !== "none" && !s.fill.startsWith("url(") ? (fill?.[3] ?? 0) * Number(s.fillOpacity) * opacityToSlide(el, sl) : 0;
    };
    const svgStrokeAlpha = (/** @type {Element} */ el, /** @type {Element} */ sl) => {
      const s = style(el), stroke = rgba(s.stroke);
      return s.stroke !== "none" ? (stroke?.[3] ?? 0) * Number(s.strokeOpacity) * opacityToSlide(el, sl) : 0;
    };
    const hasTextHalo = (/** @type {Element} */ el) => {
      if (!(el instanceof SVGTextContentElement)) return false;
      const s = style(el), stroke = rgba(s.stroke);
      return s.paintOrder.split(/\s+/).includes("stroke") && parseFloat(s.strokeWidth) >= 4 &&
        s.stroke !== "none" && (stroke?.[3] ?? 1) >= 0.95;
    };
    const lum = (/** @type {number[]} */ c) => {
      const f = (/** @type {number} */ v) => ((v /= 255) <= 0.03928 ? v / 12.92 : ((v + 0.055) / 1.055) ** 2.4);
      return 0.2126 * f(c[0]) + 0.7152 * f(c[1]) + 0.0722 * f(c[2]);
    };
    const ratio = (/** @type {number[]} */ fg, /** @type {number[]} */ bg) => {
      const a = lum(fg), b = lum(bg);
      return (Math.max(a, b) + 0.05) / (Math.min(a, b) + 0.05);
    };
    // Only solid paint can establish invisibility; poor contrast on a pattern need not hide the whole label.
    const solidContrast = (/** @type {Element} */ el) => {
      const fg = rgba(style(el).color);
      if (!fg || fg[3] < 0.05) return null;
      for (let a = /** @type {Element | null} */ (el); a; a = a.parentElement) {
        const s = style(a);
        if (s.backgroundImage !== "none") return null;
        const bg = rgba(s.backgroundColor);
        if (bg && bg[3] >= 0.95) {
          return { ratio: r2(ratio(over(fg, bg), bg)), by: a };
        }
        if (bg && bg[3] > 0.05) return null;
        if (a === stage) break;
      }
      return null;
    };
    const anims = (/** @type {Element} */ el) => [...tracked.keys()].filter(a => a.playState !== "idle" && animTarget(a) === el);
    const animInfo = (/** @type {Animation} */ a, /** @type {number} */ T) => {
      const t = timing(a);
      return { name: animName(a), phase: phase(a), p: t.progress == null ? null : r2(t.progress), start: round(t.start - T), ...(t.infinite ? { infinite: true } : { end: round(t.end - T) }), props: animProps(a) };
    };
    // the active animation on el or an ancestor (within the slide) that changes geometry, opacity or clipping
    const movingAncestor = (/** @type {Element} */ el, /** @type {RegExp} */ props = /./) => {
      const sl = slideEl();
      for (let n = /** @type {Element | null} */ (el); n && n !== stage; n = n.parentElement) {
        for (const a of anims(n)) if (phase(a) === "active" && animProps(a).some(p => props.test(p))) return { el: n, a };
        if (n === sl) break;
      }
      return null;
    };

    // ---------- visibility and causes ----------
    /** Why el is or is not visible at this position: { visible, cause?, by?, ... } with the first decisive reason. */
    const visibility = (/** @type {Element} */ el, sb = stageBox()) => {
      const sl = slideEl();
      let opacity = 1, minOp = 1, opBy = null;
      for (let n = /** @type {Element | null} */ (el); n && n !== stage; n = n.parentElement) {
        const s = style(n);
        if (s.display === "none") return { visible: false, cause: "display-none", by: n };
        if (s.contentVisibility === "hidden") return { visible: false, cause: "content-visibility", by: n };
        const o = Number(s.opacity);
        opacity *= o;
        if (o < minOp) { minOp = o; opBy = n; }
        if (n === sl) break;
      }
      const s = style(el);
      if (s.visibility !== "visible") {
        let by = el;
        while (by.parentElement && by !== sl && style(by.parentElement).visibility !== "visible") by = by.parentElement;
        return { visible: false, cause: "visibility-hidden", by, opacity };
      }
      if (opacity < 0.05) return { visible: false, cause: "opacity", by: opBy, opacity: r2(opacity) };
      const raw = el.getBoundingClientRect();
      const text = ownText(el);
      const r = text ? textRect(el) || raw : raw;
      if (!(r.right - r.left >= 1 && r.bottom - r.top >= 1)) return { visible: false, cause: "zero-size", by: el, opacity: r2(opacity) };
      const b = toStage(r, sb);
      if (b.right <= 0 || b.bottom <= 0 || b.left >= sb.w || b.top >= sb.h) return { visible: false, cause: "offstage", by: el, box: b, opacity: r2(opacity) };
      const c = clipRect(el, r);
      if (c.empty) return { visible: false, cause: "clipped", by: c.by, opacity: r2(opacity) };
      if (text && transparent(s.color) && !painted(el, s)) return { visible: false, cause: "transparent-color", by: el, opacity: r2(opacity) };
      if (text && parseFloat(s.fontSize) < 1) return { visible: false, cause: "font-size", by: el, opacity: r2(opacity) };
      if (text) {
        const k = solidContrast(el);
        if (k && k.ratio < 1.25) return { visible: false, cause: "low-contrast", by: k.by, contrast: k.ratio, opacity: r2(opacity) };
      }
      // occlusion: hit-test the visible part's center and corners against later-painted, opaque boxes
      const v = c.rect;
      const pts = [[0.5, 0.5], [0.2, 0.3], [0.8, 0.3], [0.2, 0.7], [0.8, 0.7]].map(([x, y]) => [v.left + (v.right - v.left) * x, v.top + (v.bottom - v.top) * y]);
      let covered = 0, cover = null;
      for (const [x, y] of pts) {
        if (x < 0 || y < 0 || x >= innerWidth || y >= innerHeight) continue;
        const top = document.elementsFromPoint(x, y).find(n => stage.contains(n) && n !== el && !el.contains(n) && !n.contains(el) && sl.contains(n) && painted(n, style(n)) && Number(style(n).opacity) > 0.5 && !transparent(style(n).backgroundColor));
        const self = document.elementsFromPoint(x, y);
        if (top && self.indexOf(top) < self.indexOf(el) || top && self.indexOf(el) < 0 && style(el).pointerEvents !== "none") { covered++; cover = top; }
      }
      if (covered >= 4 && cover) return { visible: false, cause: "covered", by: cover, opacity: r2(opacity) };
      // a text range spans the font's whole content area, beyond its glyph ink: a cut within a quarter em on every edge loses no ink
      const ink = text ? 0.25 * parseFloat(s.fontSize) * sb.sx : 0;
      const cut = c.by && Math.max(c.rect.left - r.left, r.right - c.rect.right, c.rect.top - r.top, r.bottom - c.rect.bottom) > ink && (c.rect.right - c.rect.left) * (c.rect.bottom - c.rect.top) < (r.right - r.left) * (r.bottom - r.top) - 4;
      return { visible: true, opacity: r2(opacity), box: b, clippedBy: cut ? c.by : null, partial: cut ? r2(((c.rect.right - c.rect.left) * (c.rect.bottom - c.rect.top)) / ((r.right - r.left) * (r.bottom - r.top))) : 1 };
    };
    const HINT = {
      "display-none": "a display:none rule or class hides it; check the selector below or the step logic that toggles it",
      "visibility-hidden": "visibility:hidden is inherited from the named element",
      opacity: "opacity reaches 0 on the named element; see the animation or rule below",
      "zero-size": "it has no width or height; give it content or an explicit size",
      offstage: "its box lies outside the 1920x1080 stage; fix its position or transform",
      clipped: "an ancestor with overflow or clip-path cuts it away; enlarge that ancestor or move the element inside it",
      "transparent-color": "the text color is transparent",
      "font-size": "font-size is 0",
      "low-contrast": "text color matches its background",
      covered: "a later-painted opaque element covers it; change z-index, order or position",
      "reveal-future": "intentional: reveal() hides future items until their step",
    };
    /** A causal explanation for el at the current position. */
    const explainEl = async (/** @type {Element} */ el) => {
      const T = /** @type {NonNullable<typeof pos>} */ (pos).T;
      const v = visibility(el);
      /** @type {any[]} */
      const reasons = [];
      const reveal = el.closest(".cr-reveal-future");
      if ((!v.visible || v.opacity < 0.5) && reveal) reasons.push({ cause: "reveal-future", element: eid(reveal), intentional: true, hint: HINT["reveal-future"] });
      if (!v.visible) {
        const by = /** @type {Element} */ (v.by);
        /** @type {any} */
        const r = { cause: v.cause, element: by ? eid(by) : null, hint: /** @type {any} */ (HINT)[/** @type {string} */ (v.cause)] };
        if (v.opacity != null && v.cause === "opacity") r.opacity = v.opacity;
        if (v.contrast) r.contrast = v.contrast;
        const prop = { "display-none": "display", "visibility-hidden": "visibility", opacity: "opacity", "transparent-color": "color", "font-size": "font-size", "zero-size": "width", clipped: "overflow" }[/** @type {string} */ (v.cause)];
        if (by && prop) {
          const driving = anims(by).filter(a => animProps(a).some(p => p === prop || p === "all" || p.replace(/-([a-z])/g, (_, c) => c.toUpperCase()) === prop.replace(/-([a-z])/g, (_, c) => c.toUpperCase())));
          if (driving.length) {
            const a = driving[0], info = /** @type {any} */ (animInfo(a, T));
            const fill = a.effect?.getTiming().fill;
            r.animation = { ...info, fill };
            if (info.phase === "before" && !/backwards|both/.test(String(fill))) r.note = `the animation has not started (starts at +${info.start}ms) and fill is "${fill}"; the stylesheet value applies until then`;
            else if (info.phase === "before") r.note = `held at its first keyframe until +${info.start}ms (fill ${fill})`;
            else if (info.phase === "after") r.note = `the animation ended at +${info.end}ms and ${/forwards|both/.test(String(fill)) ? "holds its last keyframe" : `fill "${fill}" drops it, so the stylesheet value applies`}`;
            if (a instanceof CSSAnimation) r.source = await keyframesSource(a.animationName);
          }
          if (!r.source && by) {
            const rule = ruleFor(by, prop === "overflow" ? "overflow" : prop);
            const alt = prop === "overflow" ? ruleFor(by, "clip-path") || ruleFor(by, "overflow-x") || ruleFor(by, "overflow-y") : null;
            const use = rule || alt;
            if (use) {
              r.rule = `${use.selector} { ${prop === "overflow" && !rule ? "clip" : prop}: ${use.value} }`;
              r.source = use.inline ? site(by) : await selectorSource(use.selector);
            } else r.source = site(by);
          }
        } else if (by) r.source = site(by);
        if (v.cause === "covered") r.coveredBy = eid(by);
        reasons.push(r);
      } else {
        if (v.clippedBy) reasons.push({ cause: "partly-clipped", element: eid(v.clippedBy), visibleFraction: v.partial, hint: HINT.clipped, source: site(v.clippedBy) });
        if (v.box && (v.box.left < -1 || v.box.top < -1 || v.box.right > stageBox().w + 1 || v.box.bottom > stageBox().h + 1)) reasons.push({ cause: "partly-offstage", box: boxArr(v.box), source: site(el) });
        if (v.opacity < 0.5 && !reveal) reasons.push({ cause: "faint", opacity: v.opacity });
      }
      const mv = movingAncestor(el);
      return { target: eid(el), visible: v.visible, ...(v.opacity != null && { opacity: v.opacity }), reasons, ...(mv && { animating: { element: eid(mv.el), ...animInfo(mv.a, T) } }), source: site(el) };
    };

    // ---------- snapshot ----------
    /** @param {{all?: boolean, limit?: number, filter?: string}} [o] */
    // Micro-simulators hosted by this slide (engine/sim.js): status, logical position and "<slide>/<name>@step=N" locator.
    const simulators = (/** @type {string} */ id) => {
      const list = root.CracktroSim?.diagnostics?.().instances.filter((/** @type {any} */ s) => s.slide === id) ?? [];
      return list.length ? { simulators: list.map((/** @type {any} */ s) => ({ locator: s.locator, status: s.status, position: s.position, runId: s.runId })) } : {};
    };
    // Repository city games (repotown/repotown.js) on this slide: one-line game state each; see city() for queries.
    const citiesOn = (/** @type {number} */ index) => {
      const C = root.RepoTown;
      if (typeof C?.diagnostics !== "function") return [];
      const s = slideOf(index);
      const hosts = root.CracktroRepotown?.backdropHosts(s.el) ?? [];
      return [s.el, ...hosts].flatMap(within => C.diagnostics({ within }).cities);
    };
    const cities = (/** @type {number} */ index) => {
      const list = citiesOn(index);
      return list.length ? { cities: list.map((/** @type {any} */ c) => ({ id: c.id, game: c.game, time: c.time, npcs: c.npcs, entities: c.entities, errors: c.errors, selected: c.selected })) } : {};
    };
    const snapshot = async (o = {}) => {
      const p = /** @type {NonNullable<typeof pos>} */ (pos);
      const sl = slideEl(), sb = stageBox(), T = p.T;
      const at = here();
      const settled = at.settled || ![...tracked.keys()].some(a => a.playState !== "idle" && !timing(a).infinite && phase(a) !== "after");
      /** @type {any[]} */
      const elements = [];
      /** @type {Map<Element, any>} */
      const vis = new Map();
      const all = [sl, ...sl.querySelectorAll("*")];
      for (const el of all) {
        if (/^(defs|clipPath|mask|marker|pattern|symbol|title|desc|style|script|linearGradient|radialGradient|stop)$/i.test(el.localName)) continue;
        if (el.closest("svg") && el.localName !== "svg" && !ownText(el)) continue;
        const s = style(el);
        const v = visibility(el, sb);
        vis.set(el, v);
        if (!o.all && !salient(el, s) && !anims(el).length) continue;
        /** @type {any} */
        const rec = { id: eid(el), tag: el.localName };
        const t = ownText(el) || (el.localName === "img" ? /** @type {HTMLImageElement} */ (el).alt || "" : "");
        if (t) rec.text = t.length > 48 ? `${t.slice(0, 47)}…` : t;
        const r = v.box ?? (v.visible === false && v.cause !== "display-none" ? toStage(el.getBoundingClientRect(), sb) : null);
        if (r) rec.box = boxArr(r);
        rec.vis = v.visible ? 1 : v.cause;
        if (v.opacity != null && v.opacity < 0.99) rec.op = v.opacity;
        if (s.zIndex !== "auto") rec.z = +s.zIndex;
        if (s.transform !== "none") rec.tf = s.transform.replace(/matrix\(1, 0, 0, 1, ([-\d.e]+), ([-\d.e]+)\)/, (_, x, y) => `translate(${r1(+x)},${r1(+y)})`);
        if (v.clippedBy) rec.clip = eid(v.clippedBy);
        if (el.closest(".cr-reveal-future")) rec.reveal = "future";
        const an = anims(el).filter(a => phase(a) !== "after" || /forwards|both/.test(String(a.effect?.getTiming().fill)));
        if (an.length) rec.anim = an.map(a => { const i = animInfo(a, T); return `${i.name}:${i.phase}${i.p != null ? `@${i.p}` : ""}`; });
        elements.push(rec);
      }
      const findings = await detect({ vis, settled, sb });
      const filter = o.filter ? new RegExp(o.filter, "i") : null;
      const shown = filter ? elements.filter(e => filter.test(`${e.id} ${e.text || ""}`)) : elements;
      const limit = o.limit ?? 40;
      return {
        ...at,
        settled,
        stage: [sb.w, sb.h],
        source: bridge.moduleSource(slideOf(p.index).id) ? rel(bridge.moduleSource(slideOf(p.index).id)) : null,
        elements: shown.slice(0, limit),
        ...(shown.length > limit && { more: shown.length - limit }),
        findings,
        ...simulators(slideOf(p.index).id),
        ...cities(p.index),
        ...(slideErrors().length && { errors: slideErrors().slice(0, 20).map((/** @type {any} */ e) => ({ ...e, ...(e.source && { source: rel(e.source) }), ...(e.url && { url: rel(e.url) }) })) }),
        ...(!bridge.enabled && { note: "open the deck with ?diagnose for element source locations and early errors" }),
      };
    };

    // ---------- defect detection ----------
    /** @param {{vis: Map<Element, any>, settled: boolean, sb: ReturnType<typeof stageBox>}} c */
    const detect = async ({ vis, settled, sb }) => {
      const T = /** @type {NonNullable<typeof pos>} */ (pos).T;
      const sl = slideEl();
      /** @type {any[]} */
      const out = [];
      const add = (/** @type {any} */ f) => out.push(f);
      const moving = (/** @type {Element} */ el) => movingAncestor(el, GEOMETRY);
      const fading = (/** @type {Element} */ el) => movingAncestor(el, /^opacity$|^all$/);
      const anyMotion = (/** @type {Element} */ el) => moving(el) || fading(el);
      const cause = (/** @type {{el: Element, a: Animation} | null} */ m) => m && { animation: animName(m.a), element: eid(m.el), ...animInfo(m.a, T), props: undefined };
      const colors = settled ? bandColors() : [];
      /** @type {{el: Element, rect: any, text: string, op: number, surface: ReturnType<typeof textSurface> | null, pattern: boolean}[]} */
      const texts = [];
      /** @type {{el: Element, rect: any}[]} */
      const covers = [];
      for (const [el, v] of vis) {
        if (!v.visible && v.cause !== "low-contrast") continue;
        const s = style(el), text = ownText(el);
        const surface = text && settled ? textSurface(el, sl, colors) : null;
        let pattern = false;
        if (surface && !el.closest(".cr-reveal-future, [aria-hidden=true]") && !fading(el)) {
          const { contrast } = surface;
          const large = parseFloat(s.fontSize) >= 24 || (parseFloat(s.fontSize) >= 18.66 && +s.fontWeight >= 700);
          const need = large ? 3 : 4.5;
          if (contrast != null && contrast < need) add({ kind: "a11y", rule: "contrast", severity: "warning", element: eid(el), text: text.slice(0, 40), contrast: r2(contrast), need, source: site(el) });
          pattern = colors.length > 1 && !(large && contrast != null && contrast >= need);
        }
        if (!v.visible) continue;
        const raw = text ? textRect(el) : el.getBoundingClientRect();
        if (!raw) continue;
        const b = toStage(raw, sb);
        // offstage: content beyond the stage edge
        const content = text || MEDIA.test(el.localName);
        if (content && !ignored(el, "overflow")) {
          const over = Math.max(-b.left, -b.top, b.right - sb.w, b.bottom - sb.h);
          if (over > 1) {
            const m = moving(el);
            if (!m) add({ kind: "offstage", severity: settled ? "error" : "warning", element: eid(el), ...(text && { text: text.slice(0, 40) }), box: boxArr(b), over: round(over), source: site(el), hint: HINT.offstage });
          }
        }
        // clipped text: an inner container cuts part of it off
        if (text && v.clippedBy && v.clippedBy !== sl && !ignored(el, "overflow")) {
          const m = anyMotion(el) || anyMotion(v.clippedBy);
          const sc = style(v.clippedBy);
          if (!m) add({ kind: "clipped", severity: settled && !/auto|scroll/.test(sc.overflowX + sc.overflowY) ? "error" : "warning", element: eid(el), text: text.slice(0, 40), by: eid(v.clippedBy), visibleFraction: v.partial, overflow: `${sc.overflowX}/${sc.overflowY}`, source: site(v.clippedBy), hint: HINT.clipped });
        }
        // text overflowing its own fixed-size box
        if (text && !(el instanceof SVGElement) && !/^(inline|contents)$/.test(s.display) && !ignored(el, "overflow")) {
          // layout overflow, not glyph ink: descenders and tight line-heights are not defects
          const h = /** @type {HTMLElement} */ (el);
          const box = el.getBoundingClientRect(), slack = parseFloat(s.fontSize) * 0.25;
          const spill = Math.max(h.scrollWidth - h.clientWidth, (raw.bottom - box.bottom) / sb.sx - slack);
          if (spill > 2 && !anyMotion(el)) add({ kind: "text-overflow", severity: settled ? "error" : "warning", element: eid(el), text: text.slice(0, 40), spill: round(spill), source: site(el), hint: "text spills out of its box; shorten it, reduce font-size or let the box grow" });
        }
        if (text) {
          if (settled && el instanceof SVGTextContentElement && !ignored(el, "text-distortion") && !anyMotion(el)) {
            const m = el.getScreenCTM();
            if (m) {
              const x = Math.hypot(m.a, m.b), y = Math.hypot(m.c, m.d);
              // Uniform scaling and rotation preserve glyph proportions and perpendicular axes.
              if (x > 0 && y > 0 && (Math.max(x, y) / Math.min(x, y) > 1.05 ||
                  Math.abs(m.a * m.c + m.b * m.d) / (x * y) > 0.05)) {
                add({ kind: "svg-text-distortion", severity: "warning", element: eid(el), text: text.slice(0, 40), source: site(el), hint: "keep SVG text in an aspect-ratio-preserving viewport, or move labels outside the stretched SVG into HTML" });
              }
            }
          }
          texts.push({ el, rect: clipRect(el, textInkRect(el, raw)).rect, text, op: v.opacity, surface, pattern });
        } else if (painted(el, s) && !transparent(s.backgroundColor) && v.opacity > 0.5 && el !== sl) covers.push({ el, rect: clipRect(el, el.getBoundingClientRect()).rect });
      }
      // text/text and text/box overlap
      const area = (/** @type {any} */ a, /** @type {any} */ b) => {
        const w = Math.min(a.right, b.right) - Math.max(a.left, b.left), h = Math.min(a.bottom, b.bottom) - Math.max(a.top, b.top);
        const minW = Math.min(a.right - a.left, b.right - b.left), minH = Math.min(a.bottom - a.top, b.bottom - b.top);
        return w >= Math.max(4 * sb.sx, minW / 4) && h >= Math.max(4 * sb.sy, minH / 4) ? { w: w / sb.sx, h: h / sb.sy, x: Math.max(a.left, b.left) + w / 2, y: Math.max(a.top, b.top) + h / 2 } : null;
      };
      if (settled) {
        const graphics = [...sl.querySelectorAll("canvas, img, video, iframe, svg image, svg path, svg line, svg polyline, svg polygon, svg rect, svg circle, svg ellipse, svg use")]
          .filter(el => !el.closest("defs, clipPath, mask, marker, pattern, symbol") &&
            (el.localName !== "path" || el.hasAttribute("d")) &&
            (el.localName !== "use" || el.hasAttribute("href") || el.hasAttribute("xlink:href")) &&
            (["canvas", "img", "video", "iframe"].includes(el.localName) || svgPainted(el, sl)))
          .map(el => {
              const r = el.getBoundingClientRect();
            const stroke = el.namespaceURI === "http://www.w3.org/2000/svg" ? parseFloat(style(el).strokeWidth) / 2 || 0 : 0;
            const fillAlpha = svgFillAlpha(el, sl), strokeAlpha = svgStrokeAlpha(el, sl);
            return {
              el, fillAlpha,
              opaquePlate: el.localName === "rect" && fillAlpha >= 0.95,
              lineLike: el.localName === "line" && strokeAlpha >= 0.05 ||
                ["path", "polyline"].includes(el.localName) && fillAlpha < 0.05 && strokeAlpha >= 0.05,
              rect: { left: r.left - stroke, top: r.top - stroke, right: r.right + stroke, bottom: r.bottom + stroke },
            };
          });
        for (const a of texts) {
          if (!a.surface || a.surface.alpha >= 0.95 || ignored(a.el, "see-through-text")) continue;
          const overlappingGraphics = graphics.filter(g => !g.el.contains(a.el) && !a.el.contains(g.el) && area(a.rect, g.rect));
          const graphic = overlappingGraphics.find(g =>
            !g.opaquePlate || g.rect.left > a.rect.left || g.rect.top > a.rect.top || g.rect.right < a.rect.right || g.rect.bottom < a.rect.bottom);
          const otherText = texts.find(b => b !== a && !a.el.contains(b.el) && !b.el.contains(a.el) && area(a.rect, b.rect));
          // With no offending graphic, any remaining overlap is a fully covering opaque SVG plate.
          const onPattern = a.pattern && !overlappingGraphics.length;
          if (!a.surface.decorated && !graphic && !otherText && !onPattern) continue;
          if (a.el instanceof SVGTextContentElement && hasTextHalo(a.el) && overlappingGraphics.every(g => g.lineLike || g.opaquePlate) && !a.surface.decorated && !otherText) continue;
          add({
            kind: "see-through-text", rule: "see-through-text", severity: "error", element: eid(a.el), text: a.text.slice(0, 40),
            selector: eid(a.el), step: /** @type {NonNullable<typeof pos>} */ (pos).step,
            alpha: r2(a.surface.alpha), ...(graphic && { behind: eid(graphic.el) }), ...(otherText && { other: eid(otherText.el) }),
            source: site(a.el), hint: onPattern && !otherText ? "text sits on the band pattern; give it an opaque --surface panel" :
              "give the text an opaque --surface background; labels that cross SVG marks need a 4–6px --surface stroke halo",
          });
        }
      }
      const overlapFinding = (/** @type {any} */ a, /** @type {any} */ b, /** @type {string} */ kind, /** @type {any} */ o) => {
        const m = anyMotion(a.el) || anyMotion(b.el);
        // a confirmed collision: both legible; mid-animation ones carry the responsible animation
        const legible = a.op >= 0.9 && (b.op ?? 1) >= 0.9;
        if (!legible && !settled) return;
        add({ kind, severity: settled && legible ? "error" : "warning", element: eid(a.el), text: a.text.slice(0, 40), other: eid(b.el), ...(b.text && { otherText: b.text.slice(0, 40) }), size: [round(o.w), round(o.h)], ...(m && { transient: true, cause: cause(m) }), source: site(m ? m.el : a.el), hint: m ? "the named animation moves one element across the other; change its keyframes, delay or the layout" : "the two boxes share space; fix position, size or flow" });
      };
      for (let i = 0; i < texts.length; i++) {
        const a = texts[i];
        if (ignored(a.el, "overlap")) continue;
        for (let j = i + 1; j < texts.length; j++) {
          const b = texts[j];
          if (ignored(b.el, "overlap") || a.el.contains(b.el) || b.el.contains(a.el)) continue;
          const o = area(a.rect, b.rect);
          if (o) overlapFinding(a, b, "overlap", o);
        }
        for (const c of covers) {
          if (ignored(c.el, "overlap") || c.el.contains(a.el) || a.el.contains(c.el)) continue;
          const o = area(a.rect, c.rect);
          if (!o) continue;
          const stack = document.elementsFromPoint(o.x, o.y);
          const front = stack.indexOf(c.el), back = stack.indexOf(a.el);
          if (front !== -1 && back > front) overlapFinding(a, { el: c.el, op: 1 }, "covered", o);
        }
      }
      // missing assets
      for (const img of sl.querySelectorAll("img")) {
        const i = /** @type {HTMLImageElement} */ (img);
        if (i.complete && i.naturalWidth === 0 && i.getAttribute("src")) add({ kind: "missing-asset", severity: "error", element: eid(i), url: rel(i.currentSrc || i.src), source: site(i), hint: "the image did not load; fix the path or add the file" });
      }
      for (const e of /** @type {any[]} */ (performance.getEntriesByType("resource"))) {
        if (!(e.responseStatus >= 400)) continue;
        const name = rel(e.name);
        if (out.some(f => f.url === name)) continue;
        const user = [...sl.querySelectorAll("*")].find(n => { const bg = style(n).backgroundImage; return bg.includes(e.name) || n.getAttribute("src") === name; });
        if (user) add({ kind: "missing-asset", severity: "error", element: eid(user), url: name, status: e.responseStatus, source: site(user) });
      }
      // source code shown in one colour: ask for agent-written ANSI highlighting (CracktroDeck.ansi)
      if (settled) for (const el of sl.querySelectorAll("pre, code")) {
        if (el.localName === "code" && el.parentElement?.closest("pre")) continue;
        if (!vis.get(el)?.visible || ignored(el, "highlight")) continue;
        // innerText, not textContent: block-level line elements (.cr-ansi-l) carry no newline characters
        const lines = (/** @type {HTMLElement} */ (el).innerText ?? el.textContent ?? "").split("\n").filter(l => l.trim()).length;
        if (lines < 2) continue;
        const colors = new Set();
        let first = "";
        const walker = document.createTreeWalker(el, NodeFilter.SHOW_TEXT);
        for (let n = walker.nextNode(); n; n = walker.nextNode()) {
          const p = n.parentElement;
          // skip line-number gutters and other non-code decoration
          if (!p || !n.textContent?.trim() || p.closest(".cr-ansi-n, [aria-hidden=true]") || style(p).userSelect === "none") continue;
          first ||= n.textContent.trim();
          colors.add(style(p).color);
        }
        if (colors.size === 1) add({ kind: "unhighlighted-code", severity: "warning", element: eid(el), text: first.slice(0, 40), lines, source: site(el), hint: 'colour the code with ANSI SGR escapes and render it with CracktroDeck.ansi (mechanics-styling.md "Agentic source highlighting"); mark non-code text data-cracktro-highlight="ignore"' });
      }
      // runtime exceptions
      for (const e of bridge.errors) if (e.kind !== "resource") add({ kind: "runtime-error", severity: "error", message: String(e.message).slice(0, 200), ...(e.source && { source: rel(e.source) }) });
      // accessibility basics (axe-core adds full rules when the page has window.axe)
      for (const el of sl.querySelectorAll("img, button, a[href], [role=button], [role=img], svg[role=img]")) {
        const v = vis.get(el);
        if (!v?.visible) continue;
        const named = !!(el.getAttribute("aria-label") || el.getAttribute("aria-labelledby") || el.getAttribute("title") || (el.textContent || "").trim() || el.querySelector("img[alt]:not([alt=''])") || el.querySelector("title"));
        if (el.localName === "img" && !el.hasAttribute("alt") && el.getAttribute("role") !== "presentation") add({ kind: "a11y", rule: "image-alt", severity: "error", element: eid(el), source: site(el), hint: 'add alt text, or alt="" for decoration' });
        else if (/^(button|a)$/.test(el.localName) || el.getAttribute("role") === "button") { if (!named) add({ kind: "a11y", rule: "name", severity: "error", element: eid(el), source: site(el), hint: "give the control visible text or aria-label" }); }
        else if (el.getAttribute("role") === "img" && !named) add({ kind: "a11y", rule: "img-name", severity: "warning", element: eid(el), source: site(el) });
      }
      if (root.axe?.run && settled) {
        try {
          const res = await root.axe.run(sl, { resultTypes: ["violations"] });
          for (const v of res.violations) for (const n of v.nodes.slice(0, 5)) {
            const el = document.querySelector(n.target[0]);
            add({ kind: "a11y", rule: v.id, severity: v.impact === "minor" ? "warning" : "error", element: el && sl.contains(el) ? eid(el) : String(n.target[0]), help: v.help });
          }
        } catch (e) {
          add({ kind: "a11y", rule: "axe", severity: "warning", message: String(/** @type {Error} */ (e).message) });
        }
      }
      return out;
    };

    // ---------- public operations ----------
    const list = () => deck.list().map((/** @type {any} */ s) => {
      const sl = slideOf(s.index);
      const st = sl.steps?.();
      return { id: s.id, index: s.index, heading: s.heading, steps: 1 + (st ? Math.floor(+st[1]) || 0 : 0), ...(sl.tick && { tick: true }), ...(sl.remaining && { timed: true }), ...(bridge.moduleSource(s.id) && { source: rel(bridge.moduleSource(s.id)) }) };
    });
    const describeBoundary = (/** @type {number} */ rel, /** @type {number} */ T) => {
      const at = T + rel, labels = [];
      for (const a of tracked.keys()) {
        if (a.playState === "idle") continue;
        const t = timing(a), who = animTarget(a);
        if (Math.abs(t.start - at) < 0.5) labels.push(`start ${animName(a)} ${eid(who)}`);
        if (!t.infinite && Math.abs(t.end - at) < 0.5) labels.push(`end ${animName(a)} ${eid(who)}`);
      }
      return labels;
    };
    /** Every step and sub-step of a slide, with the animations behind each boundary. */
    const timeline = async (/** @type {string} */ ref, o = { maxSteps: 50 }) => {
      const index = findSlide(parseAddress(ref).slide);
      const id = slideOf(index).id;
      await enter(index);
      const p = /** @type {NonNullable<typeof pos>} */ (pos);
      const steps = [];
      for (let k = 0; k <= o.maxSteps; k++) {
        if (k > 0) {
          if (!bridge.stepOnly()) break;
          p.step = k; p.T = p.pin; p.visits = [0]; p.settled = false;
          collect(); applyTime(); await frames(2); collect();
        }
        /** @type {any[]} */
        const subs = [];
        /** @type {Map<Animation, any>} */
        const seen = new Map();
        await explore({ onVisit: (relT, j) => {
          if (j < 0) return;
          for (const a of tracked.keys()) if (!seen.has(a) && a.playState !== "idle") seen.set(a, { target: eid(animTarget(a)), ...animInfo(a, p.T) });
          subs.push({ address: formatAddress({ slide: id, step: k, sub: j }), t: round(relT), events: describeBoundary(relT, p.T) });
        } });
        const animations = [...seen.values()].filter(a => a.infinite || a.end > 0).map(({ phase: _, p: __, ...a }) => a);
        steps.push({ step: k, address: formatAddress({ slide: id, step: k }), duration: round(p.pin - p.T), substeps: subs, animations, ...(slideOf(index).remaining && { timed: true }) });
      }
      return { slide: id, index, source: bridge.moduleSource(id) ? rel(bridge.moduleSource(id)) : null, steps: steps.length, timeline: steps };
    };
    const inspect = async (/** @type {string} */ target) => {
      const el = resolve(target);
      const T = /** @type {NonNullable<typeof pos>} */ (pos).T;
      const s = style(el), sb = stageBox();
      const pick = ["display", "position", "visibility", "opacity", "z-index", "transform", "overflow", "clip-path", "width", "height", "max-width", "max-height", "margin", "padding", "font-size", "line-height", "color", "background-color", "flex", "grid-area", "align-self", "white-space", "text-overflow", "pointer-events", "mix-blend-mode", "filter", "will-change"];
      /** @type {Record<string, string>} */
      const styles = {};
      for (const k of pick) { const v = s.getPropertyValue(k); if (v && !/^(none|auto|normal|visible|0px|static|nowrap)$/.test(v) || k === "display" || k === "opacity" || k === "position") styles[k] = v; }
      const chain = [];
      const sl = slideEl();
      for (let n = el.parentElement; n && n !== stage; n = n.parentElement) {
        const ps = style(n);
        const c = clips(ps);
        /** @type {any} */
        const rec = { id: eid(n), display: ps.display, ...(ps.position !== "static" && { position: ps.position }), box: boxArr(toStage(n.getBoundingClientRect(), sb)) };
        if (+ps.opacity < 1) rec.opacity = +ps.opacity;
        if (ps.transform !== "none") rec.transform = ps.transform;
        if (c.x || c.y) rec.overflow = `${ps.overflowX}/${ps.overflowY}`;
        if (c.shape) rec.clip = ps.clipPath !== "none" ? ps.clipPath : ps.clip;
        if (/flex|grid/.test(ps.display)) rec.layout = ps.display.includes("grid") ? `grid ${ps.gridTemplateColumns}`.slice(0, 60) : `flex ${ps.flexDirection} gap ${ps.gap}`;
        if (ps.zIndex !== "auto") rec.z = +ps.zIndex;
        if (anims(n).length) rec.anim = anims(n).map(a => animInfo(a, T).name);
        chain.push(rec);
        if (n === sl) break;
      }
      const ex = await explainEl(el);
      const r = el.getBoundingClientRect(), cx = (r.left + r.right) / 2, cy = (r.top + r.bottom) / 2;
      const topEl = cx >= 0 && cy >= 0 && cx < innerWidth && cy < innerHeight ? document.elementFromPoint(cx, cy) : null;
      return {
        ...here(), target: eid(el), tag: el.localName, text: (el.textContent || "").replace(/\s+/g, " ").trim().slice(0, 120),
        box: boxArr(toStage(r, sb)), visible: ex.visible, reasons: ex.reasons, styles,
        animations: anims(el).map(a => ({ ...animInfo(a, T), fill: a.effect?.getTiming().fill, duration: a.effect?.getTiming().duration, easing: a.effect?.getTiming().easing })),
        ...(topEl && topEl !== el && !el.contains(topEl) && { topAtCenter: stage.contains(topEl) ? eid(topEl) : topEl.localName }),
        parents: chain, children: el.children.length, source: site(el),
      };
    };
    const explain = async (/** @type {string} */ target) => ({ ...here(), ...(await explainEl(resolve(target))) });
    /** Compare two compact snapshots: appeared, disappeared, moved, restyled. */
    const diff = (/** @type {any} */ a, /** @type {any} */ b) => {
      const A = new Map(a.elements.map((/** @type {any} */ e) => [e.id, e])), B = new Map(b.elements.map((/** @type {any} */ e) => [e.id, e]));
      const changes = [];
      for (const [id, x] of A) {
        const y = /** @type {any} */ (B.get(id));
        const ex = /** @type {any} */ (x);
        if (!y) { changes.push({ id, change: "removed" }); continue; }
        if (ex.vis === 1 && y.vis !== 1) changes.push({ id, change: "disappeared", why: y.vis, ...(ex.text && { text: ex.text }) });
        else if (ex.vis !== 1 && y.vis === 1) changes.push({ id, change: "appeared", was: ex.vis, ...(y.text && { text: y.text }) });
        else if (ex.box && y.box && ex.box.some((/** @type {number} */ n, /** @type {number} */ i) => Math.abs(n - y.box[i]) > 2)) changes.push({ id, change: "moved", from: ex.box, to: y.box });
        if ((ex.op ?? 1) !== (y.op ?? 1)) changes.push({ id, change: "opacity", from: ex.op ?? 1, to: y.op ?? 1 });
        if ((ex.z ?? null) !== (y.z ?? null)) changes.push({ id, change: "z", from: ex.z ?? null, to: y.z ?? null });
      }
      for (const [id, y] of B) if (!A.has(id)) changes.push({ id, change: "added", ...(/** @type {any} */ (y).text && { text: /** @type {any} */ (y).text }) });
      const key = (/** @type {any} */ f) => `${f.kind}|${f.rule || ""}|${f.element || f.message}|${f.other || ""}`;
      const fa = new Set(a.findings.map(key)), fb = new Set(b.findings.map(key));
      return { from: a.address, to: b.address, changes, newFindings: b.findings.filter((/** @type {any} */ f) => !fa.has(key(f))), fixedFindings: a.findings.filter((/** @type {any} */ f) => !fb.has(key(f))) };
    };
    /** Sweep every step and sub-step (plus samples between boundaries) and report each defect once, with firstSeen. */
    const scan = async (/** @type {string} */ ref, o = { samples: 1, maxSteps: 50 }) => {
      const index = findSlide(parseAddress(ref).slide);
      const id = slideOf(index).id;
      await enter(index);
      let p = /** @type {NonNullable<typeof pos>} */ (pos);
      /** @type {Map<string, any>} */
      const found = new Map();
      let positions = 0;
      for (let k = 0; k <= (o.maxSteps ?? 50); k++) {
        if (k > 0) {
          if (!bridge.stepOnly()) break;
          p.step = k; p.T = p.pin; p.visits = [0]; p.settled = false;
          collect(); applyTime(); await frames(2); collect();
        }
        /** @type {Map<Element, {seq: [string, boolean, any][], reveal: boolean}>} */
        const track = new Map();
        /** @type {Map<string, number>} */
        const overlapTime = new Map();
        let lastRel = 0;
        const record = async (/** @type {number} */ relT, /** @type {number} */ j) => {
          positions++;
          const address = formatAddress({ slide: id, step: k, ...(j >= 0 ? { sub: j } : { ms: relT }) });
          const sb = stageBox(), sl = slideEl();
          /** @type {Map<Element, any>} */
          const vis = new Map();
          for (const el of [sl, ...sl.querySelectorAll("*")]) {
            const s = style(el);
            if (!salient(el, s) || el.closest("svg") && el.localName !== "svg" && !ownText(el)) continue;
            const v = visibility(el, sb);
            vis.set(el, v);
            const t = track.get(el) ?? { seq: [], reveal: false };
            t.seq.push([address, v.visible && v.opacity >= 0.5, v]);
            if (el.closest('[class*="cr-reveal"]')) t.reveal = true;
            track.set(el, t);
          }
          const nb = nextBoundary();
          const settled = !Number.isFinite(nb) && ![...tracked.keys()].some(a => a.playState !== "idle" && !timing(a).infinite && phase(a) === "active");
          for (const f of await detect({ vis, settled, sb })) {
            const key = `${f.kind}|${f.rule || ""}|${f.element || f.message}|${f.other || ""}`;
            const prev = found.get(key);
            if (f.kind === "overlap" || f.kind === "covered") overlapTime.set(key, (overlapTime.get(key) ?? 0) + (relT - lastRel));
            if (!prev) found.set(key, { ...f, firstSeen: address, lastSeen: address, count: 1, ...(f.kind === "overlap" || f.kind === "covered" ? { step: k } : {}) });
            else {
              prev.lastSeen = address;
              prev.count++;
              if (f.severity === "error") { prev.severity = "error"; if (!prev.transient) delete prev.cause; }
              if (f.cause && !prev.cause) prev.cause = f.cause;
            }
          }
          lastRel = relT;
        };
        await explore({ onVisit: record, samples: o.samples ?? 1 });
        // legible text colliding for >= 100ms mid-animation is a confirmed transient defect
        for (const [key, ms] of overlapTime) {
          const f = found.get(key);
          if (f && f.transient && f.severity === "warning" && ms >= 100 && f.cause) { f.severity = "error"; f.duration = round(ms); }
          else if (f && f.transient) f.duration = round(ms);
        }
        // flicker: visible, then gone, then visible again within one step (reveal() items excepted)
        for (const [el, t] of track) {
          if (t.reveal) continue;
          const seq = t.seq;
          const firstOn = seq.findIndex(x => x[1]);
          if (firstOn < 0) continue;
          const gap = seq.findIndex((x, i) => i > firstOn && !x[1]);
          if (gap < 0) continue;
          const back = seq.findIndex((x, i) => i > gap && x[1]);
          if (back < 0) continue;
          await seek(seq[gap][0]);
          const ex = await explainEl(el);
          const key = `flicker||${eid(el)}|`;
          if (!found.has(key)) found.set(key, { kind: "flicker", severity: "error", element: eid(el), text: ownText(el).slice(0, 40) || undefined, visibleAt: seq[firstOn][0], firstSeen: seq[gap][0], reappears: seq[back][0], cause: ex.reasons[0], source: ex.reasons[0]?.source ?? site(el), hint: "it shows, vanishes, then returns: usually an animation with a delay but no fill-mode backwards, or a class removed one frame early" });
          // explainEl moved the position; restart this step's walk is unnecessary: later steps re-seek below
          await seek(formatAddress({ slide: id, step: k }));
          p = /** @type {NonNullable<typeof pos>} */ (pos);
        }
      }
      const findings = [...found.values()].sort((a, b) => (a.severity === b.severity ? 0 : a.severity === "error" ? -1 : 1));
      return { slide: id, index, positions, errors: findings.filter(f => f.severity === "error").length, warnings: findings.filter(f => f.severity !== "error").length, findings };
    };
    // ---------- time-aware accessibility ----------
    const norm = (/** @type {string} */ t) => String(t).toLowerCase().replace(/[^\p{L}\p{N}]+/gu, " ").trim();
    const LIVE = '[aria-live]:not([aria-live="off"]), [role=status], [role=alert], [role=log], [role=timer], [role=marquee]';
    /** Meaningful text changes between two runtime text captures (Map<block, text>): shown, hidden, text. */
    const textChanges = (/** @type {Map<Element, string>} */ a, /** @type {Map<Element, string>} */ b) => {
      /** @type {{change: string, el: Element, text: string, was?: string}[]} */
      const out = [];
      for (const [el, t] of b) {
        if (!a.has(el)) out.push({ change: "shown", el, text: t });
        else if (a.get(el) !== t) out.push({ change: "text", el, text: t, was: a.get(el) });
      }
      for (const [el, t] of a) if (!b.has(el)) out.push({ change: "hidden", el, text: t });
      return out;
    };
    /**
     * Every step and sub-step of a slide as structured, meaningful changes (text shown, hidden or rewritten), each
     * with the text that represents it to assistive technology: the step's live announcement (the runtime's own
     * stepDescribe, so it matches what a screen reader hears), the settled DOM for the entrance, or a live region.
     * Changes nothing represents are findings (rule undescribed-change).
     */
    const describe = async (/** @type {string} */ ref, o = { maxSteps: 50, samples: 1 }) => {
      const index = findSlide(parseAddress(ref).slide);
      const s = slideOf(index), id = s.id;
      await enter(index);
      const p = /** @type {NonNullable<typeof pos>} */ (pos);
      /** @type {any[]} */
      const steps = [];
      /** @type {any[]} */
      const findings = [];
      for (let k = 0; k <= (o.maxSteps ?? 50); k++) {
        /** @type {Map<Element, string>} */
        let prev = new Map();
        /** @type {any} */
        let before = null;
        if (k > 0) {
          before = bridge.stepCapture();
          if (!bridge.stepOnly()) break;
          prev = before.texts;
          p.step = k; p.T = p.pin; p.visits = [0]; p.settled = false;
          collect(); applyTime(); await frames(2); collect();
        }
        /** @type {{address: string, t: number, list: ReturnType<typeof textChanges>}[]} */
        const subs = [];
        await explore({ samples: o.samples ?? 1, onVisit: (relT, j) => {
          const now = /** @type {any} */ (bridge.stepCapture()).texts;
          const list = textChanges(prev, now);
          prev = now;
          if (list.length) subs.push({ address: formatAddress({ slide: id, step: k, ...(j >= 0 ? { sub: j } : { ms: relT }) }), t: round(relT), list });
        } });
        const final = /** @type {any} */ (bridge.stepCapture()).texts;
        /** @type {any} */
        let ann = null;
        if (k > 0) ann = bridge.stepDescribe(before, 1);
        else {
          const st = s.steps?.(), custom = s.describe?.call(s, 0, st ? Math.floor(+st[1]) || 0 : 0, 1);
          if (typeof custom === "string" && custom.trim()) ann = { source: "slide", text: custom.trim(), announcement: custom.trim() };
        }
        const said = ann ? norm(ann.announcement) : "";
        const coveredBy = (/** @type {{change: string, el: Element, text: string}} */ c) => {
          if (c.el.closest(LIVE)) return "live";
          const persists = c.change !== "hidden" && final.get(c.el) === c.text;
          if (c.change === "hidden") return k === 0 || (ann && ann.text) ? (k === 0 ? "entrance" : "announcement") : false;
          if (said && said.includes(norm(c.text))) return "announcement";
          if (ann && (ann.source === "slide" || ann.source === "authored")) return ann.source;
          if (k === 0 && persists) return "dom";
          return false;
        };
        /** @type {any[]} */
        const substeps = [];
        for (const sub of subs) {
          const changes = sub.list.filter(c => !(k === 0 && c.change === "hidden" && !subs.some(x => x !== sub && x.list.some(y => y.el === c.el && y.change !== "hidden")))).map(c => {
            const by = coveredBy(c);
            const persists = c.change !== "hidden" && final.get(c.el) === c.text;
            const rec = { change: c.change, id: eid(c.el), text: c.text.length > 80 ? `${c.text.slice(0, 79)}…` : c.text, ...(c.was != null && { was: c.was.slice(0, 80) }), ...(!persists && c.change !== "hidden" && { transient: true }), described: by || false };
            if (!by) findings.push({ kind: "a11y", rule: "undescribed-change", severity: c.change === "hidden" ? "warning" : "error", address: sub.address, element: rec.id, change: c.change, text: rec.text, ...(rec.transient && { transient: true }), source: site(c.el), hint: rec.transient ? "this text appears only mid-animation, so neither the settled DOM nor the step announcement conveys it; add it to the slide's describe() or slides.md Steps, put it in a live region, or keep it visible" : "the step changes this text but its announcement does not mention it; add a slides.md Steps item or describe(), or data-say on the element" });
            return rec;
          });
          if (changes.length) substeps.push({ address: sub.address, t: sub.t, changes });
        }
        steps.push({ step: k, address: formatAddress({ slide: id, step: k }), ...(ann && { announce: { source: ann.source, text: ann.announcement } }), substeps });
      }
      return { slide: id, index, steps: steps.length, errors: findings.filter(f => f.severity === "error").length, warnings: findings.filter(f => f.severity !== "error").length, timeline: steps, findings };
    };
    /**
     * Game state of the repository cities on a slide. With an address, seeks it first (so city(<slide>@2) reads the
     * game after step 2) and waits for the city to mount; with a live city id, reads that city as it is; with nothing,
     * lists every live city. query is a RepoTown.query() object ({ what: "npcs" }, { what: "entity", ref: "#12" }, …).
     * @param {string} [target] @param {any} [query] @param {any} [advance] Optional City time travel increment before querying.
     */
    const city = async (target, query, advance) => {
      const C = root.RepoTown;
      const read = (/** @type {string | null} */ id) => {
        // Seeking can load the city engine for the first time.
        const engine = root.RepoTown;
        if (advance != null) engine.advanceTime(id, advance);
        return engine.query(id, query ?? { what: "state" });
      };
      const none = "this page has no repository city; load the repotown.js adapter and open a game slide";
      if (target == null || target === "") {
        if (typeof C?.diagnostics !== "function") return { cities: [], hint: none };
        return query || advance != null ? read(query?.city ?? null) : C.diagnostics();
      }
      const a = parseAddress(target);
      if (typeof C?.diagnostics === "function" && !deck.slides.some((/** @type {any} */ s) => s.id === a.slide) && C.diagnostics().cities.some((/** @type {any} */ c) => c.id === a.slide))
        return read(a.slide);
      await seek(target);
      const at = here();
      /** @type {any[]} */
      let found = [];
      for (const until = Date.now() + 5000; Date.now() < until; await new Promise(r => setTimeout(r, 50))) if ((found = citiesOn(at.index)).length) break;
      if (!found.length) return { address: at.address, cities: [], hint: typeof root.RepoTown?.diagnostics === "function" ? `no live city on slide ${at.slide}` : none };
      if (!query && advance == null) return { address: at.address, cities: found };
      const id = query?.city ?? found[0].id;
      if (!found.some(c => c.id === id)) throw new Error(`No city ${id} on slide ${at.slide}; cities: ${found.map(c => c.id).join(", ")}`);
      return { address: at.address, ...read(id) };
    };
    const api = {
      version: 1,
      // plain data so a JSON-serialized result (an agent's evaluate tool) still says what it is and what to do next
      instrumented: !!bridge.enabled,
      methods: ["list", "timeline", "seek", "snapshot", "inspect", "explain", "diff", "scan", "describe", "city", "release", "position"],
      hint: `${bridge.enabled ? "" : "Reload the deck with ?diagnose for element source locations and early runtime errors. "}Call a method on the resolved object, e.g. (await CracktroDeck.deck().diagnose()).scan("<slide-id>"); see diagnose.md.`,
      list,
      timeline,
      seek,
      snapshot: async (/** @type {string} */ address, /** @type {any} */ o) => { if (address) await seek(address); return snapshot(o); },
      inspect: async (/** @type {string} */ address, /** @type {string} */ target) => { if (address) await seek(address); return inspect(target); },
      explain: async (/** @type {string} */ address, /** @type {string} */ target) => { if (address) await seek(address); return explain(target); },
      diff: async (/** @type {string} */ a, /** @type {string} */ b, /** @type {any} */ o = {}) => {
        await seek(a);
        const sa = await snapshot({ ...o, all: true, limit: Infinity });
        await seek(b);
        const sb = await snapshot({ ...o, all: true, limit: Infinity });
        return diff(sa, sb);
      },
      scan,
      describe,
      city,
      release,
      position: () => (pos ? here() : null),
    };
    return api;
  }
  root.CracktroDiagnose = { attach, parseAddress, formatAddress };
})();
