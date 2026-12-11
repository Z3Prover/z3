/* Cracktro knobs: a hardware-style control kit for micro-simulator slides (window.CracktroKnobs).
 *
 * Rotary knobs with lit tick rings, stepped selector knobs, colour dials, ribbed jog faders, two-thumb spectrum
 * bands, LED segmented switches and round push buttons, mounted in a dark enclosure with a speaker grille. Every
 * control is keyboard operable (role=slider/radiogroup, arrows, PageUp/PageDown, Home/End), pointer operable (a knob
 * points at the mouse while dragged and steps one tick per click left or right of centre), sounds like the part it
 * models through the deck's ui sound, keeps its own keys away from deck navigation and is themed by the deck: the
 * accent is the slide group's --ac/--ac2, labels use --mono. Double-click a knob or fader to restore its default.
 *
 * Standalone: CracktroKnobs.knob({ label, min, max, value }).on(v => ...).
 * Simulators: CracktroKnobs.bind(handle, "rate") or handle.knob("rate") renders a declared input as the control its
 * descriptor hints (`inputs.rate.control`), sends edits through handle.input() and reflects snapshot.inputs back.
 * Loaded on demand by CracktroSim.knobs(). Types: CracktroDeck.Knobs in runtime.d.ts. Guide: simulator.md.
 */
(function (root, factory) {
  const api = factory(root);
  if (typeof module === "object" && module.exports) module.exports = api;
  else /** @type {any} */ (root).CracktroKnobs = api;
})(typeof globalThis !== "undefined" ? globalThis : this, function (/** @type {any} */ root) {
  "use strict";

  const SVG = "http://www.w3.org/2000/svg";
  const SWEEP = 270, START = -135;
  const now = () => (typeof performance === "object" && performance && performance.now ? performance.now() : Date.now());
  const clamp = (/** @type {number} */ v, /** @type {number} */ lo, /** @type {number} */ hi) => Math.min(hi, Math.max(lo, v));
  // Mechanical feedback through the running deck's sound (CracktroDeck.uiSound: muted decks, embeds and presenter
  // views stay silent). Each kind is the part's own noise, rate-limited per control so a fast drag stays a ratchet.
  const GAP = /** @type {Record<string, number>} */ ({ knob: 28, dial: 40, fader: 45, band: 45, stop: 140 });
  const sound = (/** @type {any} */ o, /** @type {any} */ last, /** @type {string} */ kind, /** @type {any} */ opts) => {
    if (o.sound === false) return;
    const t = now();
    if (t - (last[kind] ?? -Infinity) < (GAP[kind] ?? 0)) return;
    last[kind] = t;
    root.CracktroDeck?.uiSound?.(kind, opts || {});
  };
  const doc = () => {
    if (!root.document) throw new Error("CracktroKnobs needs a document");
    return root.document;
  };
  /** @param {string} tag @param {string} [cls] @param {Record<string, any>} [attrs] */
  const h = (tag, cls, attrs) => {
    const el = doc().createElement(tag);
    if (cls) el.className = cls;
    for (const [k, v] of Object.entries(attrs || {})) if (v != null) el.setAttribute(k, String(v));
    return el;
  };
  /** @param {string} tag @param {Record<string, any>} [attrs] */
  const s = (tag, attrs) => {
    const el = doc().createElementNS(SVG, tag);
    for (const [k, v] of Object.entries(attrs || {})) el.setAttribute(k, String(v));
    return el;
  };

  // Line icons on a 24-unit grid: sun, moon, reset, play, pause, bolt.
  /** @type {Record<string, (g: any) => void>} */
  const ICONS = {
    sun(g) {
      g.append(s("circle", { cx: 12, cy: 12, r: 4 }));
      for (let i = 0; i < 8; i++) {
        const a = (i * Math.PI) / 4, c = Math.cos(a), n = Math.sin(a);
        g.append(s("line", { x1: 12 + 7 * c, y1: 12 + 7 * n, x2: 12 + 9.5 * c, y2: 12 + 9.5 * n }));
      }
    },
    moon(g) { g.append(s("path", { d: "M19 14.5A7.5 7.5 0 0 1 9.5 5a7.5 7.5 0 1 0 9.5 9.5z" })); },
    reset(g) {
      g.append(s("path", { d: "M5 12a7 7 0 1 0 2.1-5" }));
      g.append(s("path", { d: "M5 3v4.5h4.5" }));
    },
    play(g) { g.append(s("path", { d: "M8 5l11 7-11 7z" })); },
    pause(g) { g.append(s("path", { d: "M8 5v14M16 5v14" })); },
    bolt(g) { g.append(s("path", { d: "M13 3L5 14h6l-1 7 8-11h-6z" })); },
  };
  /** @param {string} name */
  const icon = name => {
    const draw = ICONS[name];
    if (!draw) throw new Error(`CracktroKnobs: unknown icon "${name}" (${Object.keys(ICONS).join(", ")})`);
    const el = s("svg", { viewBox: "0 0 24 24", class: "crk-icon", "aria-hidden": "true", focusable: "false" });
    const g = s("g", {});
    draw(g);
    el.append(g);
    return el;
  };

  const CSS = `
.crk-panel{--crk-accent:var(--ac,#79c0ff);--crk-accent2:var(--ac2,#4493f8);--crk-body:#151b23;--crk-edge:#30363d;
  --crk-ink:#c9d1d9;--crk-dim:#9198a1;--crk-off:#3d444d;--crk-cap:#262c36;
  display:flex;flex-direction:column;gap:0;padding:.9em 1.2em 1.1em;border-radius:1.4em;background:linear-gradient(#1a2029,var(--crk-body));
  border:1px solid var(--crk-edge);box-shadow:inset 0 1px 0 #ffffff14,0 .8em 2.4em #0008;color:var(--crk-ink);
  font-family:var(--mono,ui-monospace,SFMono-Regular,Menlo,monospace);font-size:clamp(11px,1.15vmin,15px);user-select:none;width:max-content;max-width:100%}
.crk-grille{height:.9em;margin:0 auto .6em;width:40%;border-radius:1em;background:radial-gradient(circle,#0d1117 38%,transparent 42%) 0 0/.55em .45em;opacity:.9}
.crk-title{text-align:center;letter-spacing:.3em;font-size:.8em;color:var(--crk-dim);text-transform:uppercase;margin-bottom:.6em}
.crk-row{display:flex;align-items:flex-end;justify-content:space-around;gap:1.6em;padding:.9em .2em}
.crk-row+.crk-row{border-top:1px solid var(--crk-edge)}
.crk-ctl{display:flex;flex-direction:column;align-items:center;gap:.45em;min-width:5.5em;flex:1 1 auto}
.crk-lbl{font-size:.78em;letter-spacing:.32em;text-transform:uppercase;color:var(--crk-dim);white-space:nowrap}
.crk-val{font-size:.78em;color:var(--crk-ink);font-variant-numeric:tabular-nums;min-height:1.2em}
.crk-ctl:focus-within .crk-lbl{color:var(--crk-accent)}
.crk-ctl[aria-disabled=true]{opacity:.45;pointer-events:none}
.crk-panel [role=slider],.crk-panel [role=radio],.crk-panel button{cursor:pointer!important;outline:none;touch-action:none}
.crk-panel [role=slider]:focus-visible,.crk-panel [role=radio]:focus-visible,.crk-panel button:focus-visible{box-shadow:0 0 0 2px var(--crk-accent)}
.crk-knob{--crk-size:6.2em}
.crk-knob.crk-sm{--crk-size:3.6em}
.crk-dial{position:relative;width:var(--crk-size);height:var(--crk-size);border-radius:50%}
.crk-ring{position:absolute;inset:0;width:100%;height:100%;overflow:visible}
.crk-ring line{stroke:var(--crk-off);stroke-width:2.2;stroke-linecap:round;transition:stroke .12s}
.crk-ring line.on{stroke:var(--crk-accent)}
.crk-ring line.major{stroke-width:3.2}
.crk-arc{position:absolute;inset:0;border-radius:50%;
  -webkit-mask:radial-gradient(circle,transparent 58%,#000 59%,#000 67%,transparent 68%);mask:radial-gradient(circle,transparent 58%,#000 59%,#000 67%,transparent 68%)}
.crk-arc.crk-level{background:conic-gradient(from -135deg,var(--crk-accent2),var(--crk-accent) calc(var(--crk-f)*270deg),var(--crk-off) 0 270deg,transparent 0)}
.crk-arc.crk-spectrum{background:conic-gradient(from -135deg,hsl(0 90% 60%),hsl(60 90% 55%),hsl(120 80% 50%),hsl(180 80% 55%),hsl(240 85% 65%),hsl(300 85% 62%),hsl(360 90% 60%) 270deg,transparent 0)}
.crk-cap{position:absolute;inset:17%;border-radius:50%;transform:rotate(var(--crk-rot,0deg));
  background:radial-gradient(circle at 50% 42%,#3a424d,var(--crk-cap) 62%),repeating-conic-gradient(#0000 0 6deg,#0006 6deg 9deg);
  background-blend-mode:multiply;box-shadow:inset 0 1px 1px #fff3,inset 0 -2px 4px #0008,0 .35em .8em #000a;border:1px solid #0b0e13}
.crk-knurl{position:absolute;inset:0;border-radius:50%;background:repeating-conic-gradient(#ffffff10 0 4deg,#0000 4deg 10deg)}
.crk-face{position:absolute;inset:16%;border-radius:50%;background:radial-gradient(circle at 50% 35%,#353d48,#1f252e 70%);box-shadow:inset 0 1px 0 #fff2}
.crk-ptr{position:absolute;left:50%;top:6%;width:9%;height:30%;margin-left:-4.5%;border-radius:1em;background:var(--crk-accent);box-shadow:0 0 .5em var(--crk-accent)}
.crk-ends{display:flex;justify-content:space-between;width:calc(var(--crk-size) + 3em);font-size:.68em;letter-spacing:.2em;color:var(--crk-dim);margin-top:-.6em;text-transform:uppercase}
.crk-swatch{display:inline-block;width:.7em;height:.7em;border-radius:50%;margin-right:.4em;vertical-align:-.05em;background:var(--crk-pick,var(--crk-accent))}
.crk-fader .crk-track{position:relative;width:13em;height:2.6em;border-radius:.6em;overflow:hidden;border:1px solid #0b0e13;
  background:linear-gradient(#0003,#0000 30%,#0000 70%,#0006),repeating-linear-gradient(90deg,#2a313b 0 .22em,#181d24 .22em .5em);
  background-position:0 0,calc(var(--crk-f,0)*-6em) 0;box-shadow:inset 0 .2em .5em #000c}
.crk-fader .crk-glint{position:absolute;inset:0;background:linear-gradient(90deg,#0009,#0000 25%,#0000 75%,#0009);pointer-events:none}
.crk-meter{position:relative;width:13em;height:.35em;border-radius:1em;background:var(--crk-off);overflow:hidden}
.crk-meter>i{position:absolute;inset:0 auto 0 0;width:calc(var(--crk-f,0)*100%);background:linear-gradient(90deg,var(--crk-accent2),var(--crk-accent));box-shadow:0 0 .6em var(--crk-accent)}
.crk-band .crk-track{position:relative;width:16em;height:1.6em;border-radius:1em;background:var(--crk-grad);border:1px solid #0b0e13;box-shadow:inset 0 .15em .4em #0008}
.crk-band .crk-shade{position:absolute;top:0;bottom:0;background:#0d1117c8}
.crk-band .crk-thumb{position:absolute;top:50%;width:.9em;height:2.3em;margin:-1.15em 0 0 -.45em;border-radius:.4em;
  background:linear-gradient(90deg,#4a525e,#2a313b);border:1px solid #0b0e13;box-shadow:0 .2em .5em #000a,inset 0 1px 0 #fff3}
.crk-band .crk-thumb::after{content:"";position:absolute;left:50%;top:22%;bottom:22%;width:2px;margin-left:-1px;background:var(--crk-accent);border-radius:1px}
.crk-switch .crk-leds{display:flex;justify-content:space-around;width:100%;padding:0 .8em}
.crk-led{width:.45em;height:.45em;border-radius:50%;background:var(--crk-off);transition:background .15s,box-shadow .15s}
.crk-led.on{background:var(--crk-accent);box-shadow:0 0 .55em var(--crk-accent)}
.crk-seg{display:flex;padding:.25em;gap:.25em;border-radius:1.2em;background:#0d1117;border:1px solid var(--crk-edge);box-shadow:inset 0 .2em .4em #000a}
.crk-seg [role=radio]{display:flex;align-items:center;justify-content:center;gap:.35em;min-width:2.8em;height:2.2em;padding:0 .7em;border:0;border-radius:1em;
  background:transparent;color:var(--crk-dim);font:inherit;font-size:.78em;letter-spacing:.2em;text-transform:uppercase;transition:background .15s,color .15s}
.crk-seg [role=radio][aria-checked=true]{background:linear-gradient(#3a424d,var(--crk-cap));color:var(--crk-ink);box-shadow:0 .15em .4em #000a,inset 0 1px 0 #fff2}
.crk-icon{width:1.35em;height:1.35em;fill:none;stroke:currentColor;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}
.crk-seg [aria-checked=true] .crk-icon{color:var(--crk-accent)}
.crk-btn{display:flex;align-items:center;justify-content:center;width:3.4em;height:3.4em;border-radius:50%;border:1px solid #0b0e13;color:var(--crk-ink);font:inherit;
  background:radial-gradient(circle at 50% 35%,#3a424d,var(--crk-cap) 70%);box-shadow:0 .3em .7em #000a,inset 0 1px 0 #fff3;transition:transform .08s,box-shadow .08s}
.crk-btn:active,.crk-btn.crk-down{transform:translateY(1px) scale(.97);box-shadow:0 .1em .3em #000a,inset 0 1px 2px #0008;color:var(--crk-accent)}
html[data-scheme=light] .crk-panel{--crk-body:#eef1f4;--crk-edge:#d1d9e0;--crk-ink:#1f2328;--crk-dim:#59636e;--crk-off:#d1d9e0;--crk-cap:#dfe4ea;
  background:linear-gradient(#f6f8fa,var(--crk-body));box-shadow:inset 0 1px 0 #fff,0 .6em 1.6em #1f232822}
@media (prefers-reduced-motion:reduce){.crk-panel *{transition:none!important}}
`;
  let styled = false;
  /** Injects the kit's stylesheet once (idempotent). Controls work unstyled in Node tests. */
  function style() {
    if (styled || !root.document?.head) return;
    styled = true;
    const tag = h("style", "", { "data-cracktro-knobs": "" });
    tag.textContent = CSS;
    root.document.head.append(tag);
  }

  /** A minimal listener set: on(fn) returns an unsubscribe function. */
  const emitter = () => {
    /** @type {Set<(v: any) => void>} */
    const fns = new Set();
    return {
      on(/** @type {(v: any) => void} */ fn) { fns.add(fn); return () => { fns.delete(fn); }; },
      emit(/** @type {any} */ v) { for (const fn of [...fns]) fn(v); },
    };
  };
  /** Steps a value along [min, max] on a key; returns undefined for keys the control does not use. */
  const keyStep = (/** @type {string} */ key, /** @type {number} */ v, /** @type {number} */ min, /** @type {number} */ max, /** @type {number} */ step) => {
    const big = Math.max(step, (max - min) / 10);
    switch (key) {
      case "ArrowRight": case "ArrowUp": return v + step;
      case "ArrowLeft": case "ArrowDown": return v - step;
      case "PageUp": return v + big;
      case "PageDown": return v - big;
      case "Home": return min;
      case "End": return max;
      default: return undefined;
    }
  };
  const snap = (/** @type {number} */ v, /** @type {number} */ min, /** @type {number} */ max, /** @type {number} */ step) => {
    const q = step > 0 ? min + Math.round((v - min) / step) * step : v;
    return clamp(Number(q.toFixed(10)), min, max);
  };
  // Shows as many decimals as the step has (0.25 → 2, 0.5 → 1), up to 4.
  const fmtNum = (/** @type {number} */ v, /** @type {number} */ step) => {
    const d = step > 0 && step < 1 ? Math.min(4, Math.max(1, (String(Number(step.toFixed(4))).split(".")[1] || "").length)) : 0;
    return v.toFixed(d);
  };
  /** Relative pointer drag: calls move(dx, dy, event) from the press point, with pointer capture; end(event) on release. */
  function drag(/** @type {any} */ el, /** @type {(dx: number, dy: number, e: any) => void} */ move, /** @type {(e: any) => void} */ start = () => {},
    /** @type {(e: any) => void} */ end = () => {}) {
    /** @type {{ id: number, x: number, y: number } | null} */
    let p = null;
    const down = (/** @type {any} */ e) => {
      if (e.button > 0) return;
      p = { id: e.pointerId, x: e.clientX, y: e.clientY };
      try { el.setPointerCapture?.(e.pointerId); } catch {}
      el.focus?.();
      e.preventDefault?.();
      start(e);
    };
    const mv = (/** @type {any} */ e) => { if (p && e.pointerId === p.id) move(e.clientX - p.x, e.clientY - p.y, e); };
    const up = (/** @type {any} */ e) => {
      if (!p || e.pointerId !== p.id) return;
      try { el.releasePointerCapture?.(e.pointerId); } catch {}
      p = null;
      if (e.type !== "pointercancel") end(e);
    };
    el.addEventListener("pointerdown", down);
    el.addEventListener("pointermove", mv);
    el.addEventListener("pointerup", up);
    el.addEventListener("pointercancel", up);
    return {
      get active() { return !!p; },
      off() { for (const [t, f] of [["pointerdown", down], ["pointermove", mv], ["pointerup", up], ["pointercancel", up]]) el.removeEventListener(t, f); },
    };
  }

  /**
   * Shared control shell: label, readout, value state, events, keyboard, disable and teardown.
   * `render(v)` paints the value; `fromKey(key, v)` maps a key to the next value (undefined: not ours).
   */
  function shell(/** @type {any} */ o, /** @type {string} */ kind, /** @type {any} */ init, /** @type {(v: any) => any} */ coerce,
    /** @type {(v: any) => void} */ render, /** @type {(v: any) => string} */ text) {
    style();
    const el = h("div", `crk-ctl crk-${kind}${o.className ? " " + o.className : ""}`);
    const ev = emitter();
    /** @type {(() => void)[]} */
    const offs = [];
    let value = coerce(init);
    let editedAt = -Infinity;
    /** @type {Record<string, number>} */
    const heard = {};
    const lbl = h("div", "crk-lbl");
    lbl.textContent = o.label || "";
    const val = h("output", "crk-val", { "aria-live": "off" });
    const ctl = {
      el,
      /** The value double-click and a panel's reset restore. */
      default: coerce(o.default ?? init),
      get value() { return value; },
      /** Sets the value; `silent` repaints without notifying listeners (reflection from the model). */
      set(/** @type {any} */ v, /** @type {{ silent?: boolean }} */ so = {}) {
        const next = coerce(v);
        const changed = JSON.stringify(next) !== JSON.stringify(value);
        const prev = value;
        value = next;
        render(value);
        if (o.readout !== false) val.textContent = text(value);
        if (changed && !so.silent) {
          editedAt = now();
          const sd = ctl.voice(prev, value);
          sound(o, heard, sd.kind, sd);
          ev.emit(value);
        }
        return ctl;
      },
      /** A user step (key or click): sets the value, or bumps the end stop when it cannot move further. */
      nudge(/** @type {any} */ v) {
        const before = JSON.stringify(value);
        ctl.set(v);
        if (JSON.stringify(value) === before) sound(o, heard, "stop", {});
        return ctl;
      },
      /** @internal the sound a change makes: { kind, dir?, f?, on? }. */
      voice: (/** @type {any} */ _prev, /** @type {any} */ _next) => /** @type {any} */ ({ kind }),
      /** Listens for user edits. Returns an unsubscribe function. */
      on: ev.on,
      /** True while the user is dragging or changed the value in the last `ms` (default 500). */
      editing(ms = 500) { return now() - editedAt < ms || dragging(); },
      disable(/** @type {boolean} */ off = true) {
        el.setAttribute("aria-disabled", String(!!off));
        for (const f of el.querySelectorAll?.("[tabindex]") || []) f.setAttribute("tabindex", off ? "-1" : "0");
        return ctl;
      },
      /** Removes listeners and detaches the element. */
      close() { for (const f of offs.splice(0)) f(); el.remove?.(); },
      /** @internal */ offs, lbl, val,
    };
    let dragging = () => false;
    /** @internal wires keys and drag on the focusable part. */
    ctl.wire = (/** @type {any} */ focus, /** @type {(key: string, v: any) => any} */ fromKey, /** @type {any} */ dragger) => {
      const kd = (/** @type {any} */ e) => {
        const next = fromKey(e.key, value);
        if (next === undefined) return;
        e.stopPropagation();
        e.preventDefault?.();
        ctl.nudge(next);
      };
      focus.addEventListener("keydown", kd);
      offs.push(() => focus.removeEventListener("keydown", kd));
      if (dragger) { dragging = () => dragger.active; offs.push(dragger.off); }
      if (dragger && o.resettable !== false) {
        const dbl = () => ctl.set(ctl.default);
        focus.addEventListener("dblclick", dbl);
        offs.push(() => focus.removeEventListener("dblclick", dbl));
      }
    };
    return ctl;
  }

  /**
   * Rotary knob. Numeric: `min`, `max`, `step`, `value`. Stepped selector: `choices` (strings or {value,label}),
   * detents with the first/last labels at the ends. `ring`: "ticks" (default; `ticks` count), "level" (a lit arc) or
   * "spectrum" (a hue ring; the readout shows the picked colour). `size`: "lg" (default) or "sm".
   */
  function knob(/** @type {any} */ o = {}) {
    const choices = o.choices ? o.choices.map((/** @type {any} */ c) => (typeof c === "object" ? c : { value: c, label: String(c) })) : null;
    const min = choices ? 0 : o.min ?? 0, max = choices ? choices.length - 1 : o.max ?? 1;
    if (!(max > min)) throw new Error("CracktroKnobs.knob: needs min < max (or two or more choices)");
    const step = choices ? 1 : o.step ?? (max - min) / 100;
    const idx = (/** @type {any} */ v) => (choices ? Math.max(0, choices.findIndex((/** @type {any} */ c) => c.value === v)) : v);
    const out = (/** @type {number} */ i) => (choices ? choices[i].value : i);
    const fmt = o.format || ((/** @type {any} */ v) => choices ? choices[idx(v)].label : `${fmtNum(v, step)}${o.unit ? " " + o.unit : ""}`);
    const ring = o.ring || "ticks";
    const n = choices ? choices.length : o.ticks ?? 21;
    const hue = (/** @type {number} */ f) => Math.round(f * 360);
    const frac = (/** @type {number} */ i) => (i - min) / (max - min);
    /** @type {any[]} */
    const ticks = [];
    let dial = /** @type {any} */ (null), cap = /** @type {any} */ (null);
    const render = (/** @type {any} */ v) => {
      const f = frac(idx(v));
      dial.style.setProperty("--crk-f", f.toFixed(4));
      cap.style.setProperty("--crk-rot", `${(START + f * SWEEP).toFixed(1)}deg`);
      if (ring === "spectrum") ctl.el.style.setProperty("--crk-pick", `hsl(${hue(f)} 90% 60%)`);
      ticks.forEach((t, i) => t.setAttribute("class", `${i / (n - 1) <= f + 1e-9 ? "on" : ""}${choices || i % 5 === 0 ? " major" : ""}`.trim()));
      dial.setAttribute("aria-valuenow", String(idx(v)));
      dial.setAttribute("aria-valuetext", fmt(v));
    };
    const ctl = shell(o, `knob${o.size === "sm" ? " crk-sm" : ""}`, o.value ?? out(min), v => out(snap(Number(idx(v)), min, max, step)),
      v => render(v), v => fmt(v));
    dial = h("div", "crk-dial", { role: "slider", tabindex: 0, "aria-label": o.label || "knob", "aria-valuemin": min, "aria-valuemax": max });
    if (ring === "ticks") {
      const svg = s("svg", { viewBox: "0 0 100 100", class: "crk-ring", "aria-hidden": "true" });
      for (let i = 0; i < n; i++) {
        const a = ((START + (i / (n - 1)) * SWEEP - 90) * Math.PI) / 180;
        const t = s("line", { x1: 50 + 41 * Math.cos(a), y1: 50 + 41 * Math.sin(a), x2: 50 + 48 * Math.cos(a), y2: 50 + 48 * Math.sin(a) });
        ticks.push(t);
        svg.append(t);
      }
      dial.append(svg);
    } else {
      dial.append(h("div", `crk-arc crk-${ring === "spectrum" ? "spectrum" : "level"}`, { "aria-hidden": "true" }));
    }
    cap = h("div", "crk-cap", { "aria-hidden": "true" });
    const face = h("div", "crk-face");
    cap.append(h("div", "crk-knurl"), face, h("div", "crk-ptr"));
    dial.append(cap);
    ctl.el.append(dial);
    if (choices && o.ends !== false) {
      const ends = h("div", "crk-ends", { "aria-hidden": "true" });
      const a = h("span"), b = h("span");
      a.textContent = choices[0].label;
      b.textContent = choices[choices.length - 1].label;
      ends.append(a, b);
      ctl.el.append(ends);
    }
    if (ring === "spectrum") ctl.val.append(h("span", "crk-swatch"));
    ctl.el.append(ctl.lbl);
    if (o.readout !== false) ctl.el.append(ctl.val);
    let from = 0, moved = false, sx = 0, /** @type {number | undefined} */ aimed;
    // The pointer turns the knob: drag and its pointer follows the mouse around the centre (never jumping across the
    // dead zone at the bottom); a click without a drag steps one tick, left of centre down, right of centre up.
    // `drag: "linear"` turns by distance instead: up or right is clockwise, `sensitivity` px for the full sweep.
    const linear = o.drag === "linear";
    const px = o.sensitivity ?? 180;
    const tick = choices ? 1 : Math.max(step, (max - min) / Math.max(1, n - 1));
    const centre = () => {
      const r = dial.getBoundingClientRect?.();
      if (!r || !r.width) return undefined;
      return { x: r.left + r.width / 2, y: (r.top ?? 0) + (r.height || r.width) / 2, r: r.width / 2 };
    };
    const aim = (/** @type {any} */ e) => {
      const c = centre();
      if (!c) return undefined;
      const dx = e.clientX - c.x, dy = e.clientY - c.y;
      if (Math.hypot(dx, dy) < c.r * 0.12) return undefined;
      const f = clamp(((Math.atan2(dx, -dy) * 180) / Math.PI - START) / SWEEP, 0, 1);
      aimed = aimed !== undefined && Math.abs(f - aimed) > 0.5 ? (aimed < 0.5 ? 0 : 1) : f;
      return aimed;
    };
    const d = drag(dial, (dx, dy, e) => {
      if (!moved && Math.hypot(dx, dy) < 4) return;
      moved = true;
      if (linear) return ctl.set(out(snap(from + ((dx - dy) / px) * (max - min), min, max, step)));
      const f = aim(e);
      if (f !== undefined) ctl.set(out(snap(min + f * (max - min), min, max, step)));
    }, e => {
      from = idx(ctl.value);
      moved = false;
      aimed = undefined;
      sx = e.clientX;
    }, () => {
      if (moved || o.clickStep === false) return;
      const c = centre();
      if (!c || Math.abs(sx - c.x) < c.r * 0.12) return;
      ctl.nudge(out(snap(idx(ctl.value) + (sx < c.x ? -tick : tick), min, max, step)));
    });
    ctl.voice = (/** @type {any} */ a, /** @type {any} */ b) => ({
      kind: choices ? "dial" : "knob",
      dir: Math.sign(idx(b) - idx(a)),
      f: frac(idx(b)),
    });
    ctl.wire(dial, (key, v) => {
      const next = keyStep(key, idx(v), min, max, step);
      return next === undefined ? undefined : out(snap(next, min, max, step));
    }, d);
    ctl.set(ctl.value, { silent: true });
    return ctl;
  }

  /** A knob with a coloured ring: `ring` "level" (default) or "spectrum". */
  const dial = (/** @type {any} */ o = {}) => knob({ ring: "level", ...o });

  /** Ribbed jog strip with a fill meter: drag sideways to scrub, the ribs scroll with the value. */
  function fader(/** @type {any} */ o = {}) {
    const min = o.min ?? 0, max = o.max ?? 1, step = o.step ?? (max - min) / 100;
    if (!(max > min)) throw new Error("CracktroKnobs.fader: needs min < max");
    const fmt = o.format || ((/** @type {number} */ v) => `${fmtNum(v, step)}${o.unit ? " " + o.unit : ""}`);
    let track = /** @type {any} */ (null), meter = /** @type {any} */ (null);
    const ctl = shell(o, "fader", o.value ?? min, v => snap(Number(v), min, max, step), v => {
      const f = ((v - min) / (max - min)).toFixed(4);
      track.style.setProperty("--crk-f", f);
      meter.style.setProperty("--crk-f", f);
      track.setAttribute("aria-valuenow", String(v));
      track.setAttribute("aria-valuetext", fmt(v));
    }, v => fmt(v));
    track = h("div", "crk-track", { role: "slider", tabindex: 0, "aria-label": o.label || "fader", "aria-valuemin": min, "aria-valuemax": max, "aria-orientation": "horizontal" });
    track.append(h("div", "crk-glint"));
    meter = h("div", "crk-meter", { "aria-hidden": "true" });
    meter.append(h("i"));
    ctl.el.append(track, meter, ctl.lbl);
    if (o.readout !== false) ctl.el.append(ctl.val);
    let from = 0;
    const px = o.sensitivity ?? 220;
    const d = drag(track, dx => ctl.set(from + (dx / px) * (max - min)), () => { from = ctl.value; });
    ctl.voice = (/** @type {number} */ a, /** @type {number} */ b) => ({ kind: "fader", dir: Math.sign(b - a), f: (b - min) / (max - min) });
    ctl.wire(track, (key, v) => keyStep(key, v, min, max, step), d);
    ctl.set(ctl.value, { silent: true });
    return ctl;
  }

  const SPECTRUM = "linear-gradient(90deg,#7b2ff7,#3b5bfd,#22c3e6,#2fd07b,#e8e540,#f79a2f,#f2453d)";
  /**
   * Two-thumb range over a gradient track (`gradient`: CSS image, default the visible spectrum). Value is [low, high];
   * each thumb is its own role=slider; pressing the track moves the nearer thumb there; thumbs never cross.
   */
  function band(/** @type {any} */ o = {}) {
    const min = o.min ?? 0, max = o.max ?? 1, step = o.step ?? (max - min) / 100;
    if (!(max > min)) throw new Error("CracktroKnobs.band: needs min < max");
    const fmt1 = o.format || ((/** @type {number} */ v) => `${fmtNum(v, step)}${o.unit ? " " + o.unit : ""}`);
    const fmt = (/** @type {number[]} */ v) => `${fmt1(v[0])} – ${fmt1(v[1])}`;
    const coerce = (/** @type {any} */ v) => {
      const a = snap(Number(v?.[0] ?? min), min, max, step), b = snap(Number(v?.[1] ?? max), min, max, step);
      return a <= b ? [a, b] : [b, a];
    };
    let track = /** @type {any} */ (null);
    /** @type {any[]} */
    const thumbs = [], shades = [];
    const pct = (/** @type {number} */ v) => `${(((v - min) / (max - min)) * 100).toFixed(3)}%`;
    const ctl = shell(o, "band", o.value ?? [min, max], coerce, v => {
      thumbs.forEach((t, i) => {
        t.style.left = pct(v[i]);
        t.setAttribute("aria-valuenow", String(v[i]));
        t.setAttribute("aria-valuetext", fmt1(v[i]));
        t.setAttribute(i ? "aria-valuemin" : "aria-valuemax", String(v[1 - i]));
      });
      shades[0].style.width = pct(v[0]);
      shades[1].style.left = pct(v[1]);
      shades[1].style.right = "0";
    }, fmt);
    track = h("div", "crk-track");
    track.style.setProperty("--crk-grad", o.gradient || SPECTRUM);
    for (let i = 0; i < 2; i++) {
      const sh = h("div", "crk-shade", { "aria-hidden": "true" });
      if (!i) sh.style.left = "0";
      shades.push(sh);
      track.append(sh);
    }
    const names = o.thumbs || ["low", "high"];
    for (let i = 0; i < 2; i++) {
      const t = h("div", "crk-thumb", {
        role: "slider", tabindex: 0, "aria-label": `${o.label || "band"} ${names[i]}`,
        "aria-valuemin": min, "aria-valuemax": max, "aria-orientation": "horizontal",
      });
      thumbs.push(t);
      track.append(t);
      const kd = (/** @type {any} */ e) => {
        const cur = ctl.value, next = keyStep(e.key, cur[i], i ? cur[0] : min, i ? max : cur[1], step);
        if (next === undefined) return;
        e.stopPropagation();
        e.preventDefault?.();
        const v = cur.slice();
        v[i] = clamp(next, i ? cur[0] : min, i ? max : cur[1]);
        ctl.nudge(v);
      };
      t.addEventListener("keydown", kd);
      ctl.offs.push(() => t.removeEventListener("keydown", kd));
    }
    // Pressing the track grabs the nearer thumb and follows the pointer in absolute track coordinates.
    let grab = 0;
    const at = (/** @type {any} */ e) => {
      const r = track.getBoundingClientRect?.();
      if (!r || !r.width) return undefined;
      return min + clamp((e.clientX - r.left) / r.width, 0, 1) * (max - min);
    };
    const d = drag(track, (_dx, _dy, e) => {
      const x = at(e);
      if (x === undefined) return;
      const v = ctl.value.slice();
      v[grab] = clamp(x, grab ? v[0] : min, grab ? max : v[1]);
      ctl.set(v);
    }, e => {
      const x = at(e), v = ctl.value;
      if (x === undefined) return;
      grab = Math.abs(x - v[0]) <= Math.abs(x - v[1]) ? (x > v[1] ? 1 : 0) : 1;
      if (v[0] === v[1]) grab = x >= v[1] ? 1 : 0;
      thumbs[grab].focus?.();
      const n = v.slice();
      n[grab] = x;
      ctl.set(n);
    });
    ctl.wire(track, () => undefined, d);
    ctl.voice = (/** @type {number[]} */ a, /** @type {number[]} */ b) => {
      const i = b[1] !== a[1] ? 1 : 0;
      return { kind: "band", dir: Math.sign(b[i] - a[i]), f: (b[i] - min) / (max - min) };
    };
    ctl.el.append(track, ctl.lbl);
    if (o.readout !== false) ctl.el.append(ctl.val);
    ctl.set(ctl.value, { silent: true });
    return ctl;
  }

  /**
   * Segmented switch with an LED over each position. `options`: strings or { value, label, icon } (icon: sun, moon,
   * reset, play, pause, bolt). Booleans: `options` [false, true] labelled OFF/ON unless given. A role=radiogroup:
   * arrows move, Space/Enter on a segment selects it.
   */
  function toggle(/** @type {any} */ o = {}) {
    const opts = (o.options || [{ value: false, label: "off" }, { value: true, label: "on" }])
      .map((/** @type {any} */ c) => (typeof c === "object" && c !== null ? c : { value: c, label: String(c) }));
    if (opts.length < 2) throw new Error("CracktroKnobs.switch: needs two or more options");
    const idx = (/** @type {any} */ v) => opts.findIndex((/** @type {any} */ c) => c.value === v);
    /** @type {any[]} */
    const segs = [], leds = [];
    const ctl = shell(o, "switch", o.value ?? opts[0].value, v => (idx(v) >= 0 ? v : opts[0].value), v => {
      const k = idx(v);
      segs.forEach((b, i) => {
        b.setAttribute("aria-checked", String(i === k));
        b.setAttribute("tabindex", i === k ? "0" : "-1");
      });
      leds.forEach((l, i) => l.setAttribute("class", `crk-led${i === k ? " on" : ""}`));
    }, v => opts[idx(v)]?.label ?? "");
    const ledRow = h("div", "crk-leds", { "aria-hidden": "true" });
    const seg = h("div", "crk-seg", { role: "radiogroup", "aria-label": o.label || "switch" });
    opts.forEach((/** @type {any} */ c, /** @type {number} */ i) => {
      const led = h("span", "crk-led");
      leds.push(led);
      ledRow.append(led);
      const b = h("div", "", { role: "radio", tabindex: -1, "aria-label": c.label });
      if (c.icon) b.append(icon(c.icon));
      if (!c.icon || o.labels) { const t = h("span"); t.textContent = c.label; b.append(t); }
      const click = () => { ctl.set(c.value); b.focus?.(); };
      b.addEventListener("click", click);
      ctl.offs.push(() => b.removeEventListener("click", click));
      segs.push(b);
      seg.append(b);
    });
    ctl.el.append(ledRow, seg, ctl.lbl);
    if (o.readout === true) ctl.el.append(ctl.val);
    ctl.voice = (/** @type {any} */ a, /** @type {any} */ b) => ({ kind: "switch", on: b === false ? false : idx(b) >= idx(a), dir: Math.sign(idx(b) - idx(a)) });
    ctl.wire(seg, (key, v) => {
      const k = idx(v);
      const next = key === "ArrowRight" || key === "ArrowDown" ? k + 1 : key === "ArrowLeft" || key === "ArrowUp" ? k - 1
        : key === "Home" ? 0 : key === "End" ? opts.length - 1 : key === " " || key === "Enter" ? (k + 1) % opts.length : undefined;
      if (next === undefined) return undefined;
      const n = opts[clamp(next, 0, opts.length - 1)].value;
      queueMicrotask(() => segs[idx(n)]?.focus?.());
      return n;
    }, null);
    ctl.set(ctl.value, { silent: true });
    return ctl;
  }

  /** Round push button with an icon (default "reset") and a label; on(fn) fires on each press. */
  function button(/** @type {any} */ o = {}) {
    style();
    const el = h("div", `crk-ctl crk-button${o.className ? " " + o.className : ""}`);
    const ev = emitter();
    const b = h("button", "crk-btn", { type: "button", "aria-label": o.label || o.icon || "button" });
    b.append(icon(o.icon || "reset"));
    const lbl = h("div", "crk-lbl");
    lbl.textContent = o.label || "";
    el.append(b, lbl);
    const press = () => ev.emit(o.value);
    const heard = {};
    const clicked = () => { sound(o, heard, "button", {}); press(); };
    const kd = (/** @type {any} */ e) => { if (e.key === " " || e.key === "Enter") e.stopPropagation(); };
    b.addEventListener("click", clicked);
    b.addEventListener("keydown", kd);
    const ctl = {
      el, button: b,
      get value() { return o.value; },
      set() { return ctl; },
      on: ev.on,
      editing() { return false; },
      /** Presses the button programmatically (fires listeners). */
      press,
      disable(off = true) { b.disabled = !!off; el.setAttribute("aria-disabled", String(!!off)); return ctl; },
      close() { b.removeEventListener("click", clicked); b.removeEventListener("keydown", kd); el.remove?.(); },
    };
    return ctl;
  }

  /**
   * Dark enclosure with a speaker grille: `rows` of controls (or elements), separated by dividers. `title` adds an
   * engraved caption; `grille: false` drops the grille. add(row) appends a row; close() closes every control.
   */
  function panel(/** @type {any} */ o = {}) {
    style();
    const el = h("div", `crk-panel${o.className ? " " + o.className : ""}`, { role: "group", "aria-label": o.title || o.label || "controls" });
    if (o.grille !== false) el.append(h("div", "crk-grille", { "aria-hidden": "true" }));
    if (o.title) { const t = h("div", "crk-title"); t.textContent = o.title; el.append(t); }
    /** @type {any[]} */
    const controls = [];
    const p = {
      el, controls,
      add(/** @type {any[]} */ row) {
        const r = h("div", "crk-row");
        for (const c of row) {
          if (c && c.el) controls.push(c);
          r.append(c && c.el ? c.el : c);
        }
        el.append(r);
        return p;
      },
      close() { for (const c of controls.splice(0)) c.close(); el.remove?.(); },
    };
    for (const row of o.rows || []) p.add(row);
    return p;
  }

  // ---- simulator wiring -------------------------------------------------------------------------------------------

  /** The control a descriptor renders as by default: CHOICE uses a switch up to three choices, a stepped knob above. */
  const defaultAs = (/** @type {any} */ d) => d.kind === "RANGE" ? "knob" : d.kind === "TOGGLE" ? "switch" : d.kind === "TRIGGER" ? "button"
    : d.choices.length <= 3 ? "switch" : "knob";
  const find = (/** @type {any} */ handle, /** @type {string} */ name) => {
    const d = (handle.inputs || []).find((/** @type {any} */ x) => x.name === name);
    if (!d) throw new Error(`CracktroKnobs: ${handle.address || "simulator"} declares no input ${name} (await handle.ready first)`);
    return d;
  };
  /** The declared default of a non-trigger input, in its wire form (enum name, bool, number). */
  const defaultOf = (/** @type {any} */ d) => d.kind === "CHOICE" ? d.choices[d.defaultValue] ?? d.choices[0] : d.kind === "TOGGLE" ? !!d.defaultValue : d.defaultValue;
  const current = (/** @type {any} */ handle, /** @type {any} */ d) => handle.latest?.()?.inputs?.[d.name] ?? defaultOf(d);
  /** Sends edits and reflects snapshot.inputs (when not mid-edit); returns the control with close() unwiring both. */
  function wire(/** @type {any} */ handle, /** @type {any} */ ctl, /** @type {(v: any) => Record<string, any>} */ toInput,
    /** @type {((inputs: any) => any) | null} */ fromInputs) {
    const offs = [ctl.on((/** @type {any} */ v) => {
      handle.input(toInput(v)).catch((/** @type {any} */ e) => root.console?.warn?.(`CracktroKnobs: ${e.message}`));
    })];
    if (fromInputs) offs.push(handle.onFrame((/** @type {any} */ s) => {
      if (!s.inputs || ctl.editing()) return;
      const v = fromInputs(s.inputs);
      if (v !== undefined) ctl.set(v, { silent: true });
    }));
    const close = ctl.close;
    ctl.close = () => { for (const f of offs.splice(0)) f(); close(); };
    return ctl;
  }

  /**
   * Renders one declared simulator input as a control and wires it: `o.as` (knob, dial, fader, switch, button) or
   * the descriptor's `control` hint picks the component ("slider" maps to the fader, "select"/"checkbox" to a switch
   * or stepped knob). Other options pass through (label, ring, size, options with icons, format, …).
   */
  function bind(/** @type {any} */ handle, /** @type {string} */ name, /** @type {any} */ o = {}) {
    const d = find(handle, name);
    const hint = o.as || d.control || defaultAs(d);
    const as = { slider: "fader", checkbox: "switch", select: d.kind === "CHOICE" && d.choices.length > 3 ? "knob" : "switch" }[/** @type {string} */ (hint)] || hint;
    const base = { label: d.label, unit: d.unit, ...o };
    if (d.kind === "TRIGGER") {
      if (as !== "button") throw new Error(`CracktroKnobs: trigger ${name} renders as a button, not ${as}`);
      // Bool triggers carry no range (min = max = 0); numeric ones send their declared default.
      const value = o.value ?? (d.max > d.min ? d.defaultValue : true);
      return wire(handle, button({ icon: "bolt", ...base, value }), v => ({ [name]: v }), null);
    }
    const value = current(handle, d);
    const from = (/** @type {any} */ inputs) => inputs[name];
    const to = (/** @type {any} */ v) => ({ [name]: v });
    if (d.kind === "RANGE") {
      const range = { min: d.min, max: d.max, step: d.step, default: d.defaultValue, value, ...base };
      if (as === "knob") return wire(handle, knob(range), to, from);
      if (as === "dial") return wire(handle, dial(range), to, from);
      if (as === "fader") return wire(handle, fader(range), to, from);
      throw new Error(`CracktroKnobs: range ${name} renders as knob, dial or fader, not ${as}`);
    }
    if (d.kind === "TOGGLE") {
      if (as !== "switch") throw new Error(`CracktroKnobs: toggle ${name} renders as a switch, not ${as}`);
      return wire(handle, toggle({ default: !!d.defaultValue, value, ...base }), to, from);
    }
    const names = o.labels || {};
    const choices = d.choices.map((/** @type {string} */ c) => ({ value: c, label: names[c] ?? c.toLowerCase().replace(/_/g, " ") }));
    if (as === "knob") return wire(handle, knob({ choices, default: defaultOf(d), value, ...base }), to, from);
    if (as === "switch") return wire(handle, toggle({ options: o.options || choices, default: defaultOf(d), value, ...base }), to, from);
    throw new Error(`CracktroKnobs: choice ${name} renders as a knob or switch, not ${as}`);
  }

  /** A two-thumb band over two RANGE inputs [low, high] sharing one scale (the low input's min, the high's max). */
  function simBand(/** @type {any} */ handle, /** @type {[string, string]} */ names, /** @type {any} */ o = {}) {
    const [a, b] = names.map(n => find(handle, n));
    if (a.kind !== "RANGE" || b.kind !== "RANGE") throw new Error(`CracktroKnobs: band ${names.join("/")} needs two range inputs`);
    const ctl = band({ label: `${a.label}`, min: a.min, max: b.max, step: Math.min(a.step, b.step), unit: a.unit,
      value: [current(handle, a), current(handle, b)], default: [a.defaultValue, b.defaultValue], ...o });
    return wire(handle, ctl, v => ({ [a.name]: v[0], [b.name]: v[1] }), inputs =>
      inputs[a.name] === undefined || inputs[b.name] === undefined ? undefined : [inputs[a.name], inputs[b.name]]);
  }

  /**
   * A complete control panel for a simulator. `layout`: rows of input names, { name, ...options } entries,
   * { band: [low, high], ...options } entries or prebuilt controls; omit it for one control per declared input
   * (three per row). `o.reset` (default true) adds a RESET button that restores every declared default;
   * other options go to panel() (title, grille, className).
   */
  function simPanel(/** @type {any} */ handle, /** @type {any} */ layout, /** @type {any} */ o = {}) {
    const inputs = handle.inputs || [];
    if (!inputs.length) throw new Error(`CracktroKnobs: ${handle.address || "simulator"} declares no inputs (await handle.ready first)`);
    let rows = layout;
    if (!rows) {
      rows = [];
      for (let i = 0; i < inputs.length; i += 3) rows.push(inputs.slice(i, i + 3).map((/** @type {any} */ d) => d.name));
    }
    const build = (/** @type {any} */ c) => typeof c === "string" ? bind(handle, c)
      : c && c.el ? c
      : c && c.band ? simBand(handle, c.band, c)
      : bind(handle, c.name, c);
    const built = rows.map((/** @type {any[]} */ row) => row.map(build));
    if (o.reset !== false) {
      const reset = button({ label: "reset", icon: "reset" });
      reset.on(() => {
        const v = Object.fromEntries(inputs.filter((/** @type {any} */ d) => d.kind !== "TRIGGER").map((/** @type {any} */ d) => [d.name, defaultOf(d)]));
        handle.input(v).catch((/** @type {any} */ e) => root.console?.warn?.(`CracktroKnobs: ${e.message}`));
        for (const row of built) for (const c of row) if (c.default !== undefined) c.set(c.default, { silent: true });
      });
      if (built.length) built[built.length - 1].push(reset);
      else built.push([reset]);
    }
    const { reset: _r, ...rest } = o;
    return panel({ title: rest.title, ...rest, rows: built });
  }

  return {
    knob, dial, fader, band, switch: toggle, toggle, button, panel, icon, style,
    bind, simBand, simPanel,
    /** Names of the built-in icons. */
    ICONS: Object.keys(ICONS),
  };
});
