/* Hierarchical, canvas-based treemaps. Browser: CracktroTreemap; Node: require().
 * Layout and normalization are dependency-free; the viewer uses CracktroDeck.h.
 * See treemap.md for input, navigation, lifecycle and scaling limits.
 */
(function (root, factory) {
  const api = factory(root);
  if (typeof module === "object" && module.exports) module.exports = api;
  else root.CracktroTreemap = api;
})(typeof globalThis !== "undefined" ? globalThis : this, function (root) {
  "use strict";

  const PALETTE = ["#0072b2", "#a85800", "#007f5c", "#975583", "#176d91", "#b74700", "#655b00", "#666666"];
  const clamp = (n, lo, hi) => Math.max(lo, Math.min(hi, n));
  const fail = message => { throw new Error(`CracktroTreemap: ${message}`); };
  let tooltipId = 0;

  /** Nested node, array of nested roots, or { nodes: [{ id, parent?, value? }] }. Never mutates input. */
  function normalize(input) {
    const nodes = [], byId = new Map();
    const forest = { id: null, label: "Forest", parent: null, children: [], total: 0, leaves: 0 };
    byId.set(null, forest);
    const add = (source, parent) => {
      if (!source || typeof source !== "object" || Array.isArray(source)) fail("every node must be an object");
      const id = source.id == null ? `@node:${nodes.length}` : String(source.id);
      if (!id || byId.has(id)) fail(`empty or duplicate id: ${id}`);
      const value = source.value ?? 1;
      if (typeof value !== "number" || !Number.isFinite(value) || value < 0) fail(`node ${id}: value must be finite and nonnegative`);
      const node = { id, label: String(source.label ?? source.name ?? id), value, parent, children: [], total: 0, leaves: 0 };
      if (source.color != null) node.color = String(source.color);
      if (source.icon != null) node.icon = String(source.icon);
      if (source.data !== undefined) node.data = source.data;
      nodes.push(node); byId.set(id, node);
      return node;
    };
    if (input && !Array.isArray(input) && Array.isArray(input.nodes)) {
      for (const source of input.nodes) add(source, source?.parent == null ? null : String(source.parent));
      for (const node of nodes) {
        const parent = byId.get(node.parent);
        if (!parent) fail(`node ${node.id}: unknown parent ${node.parent}`);
        parent.children.push(node);
      }
    } else {
      const seen = new WeakSet();
      const roots = Array.isArray(input) ? input : [input];
      const stack = roots.map(source => ({ source, parent: forest })).reverse();
      while (stack.length) {
        const { source, parent } = stack.pop();
        if (source && typeof source === "object") {
          if (seen.has(source)) fail("cyclic or shared nested node");
          seen.add(source);
        }
        const node = add(source, parent.id);
        parent.children.push(node);
        if (source.children != null && !Array.isArray(source.children)) fail(`node ${node.id}: children must be an array`);
        const children = source.children || [];
        for (let i = children.length - 1; i >= 0; i--) stack.push({ source: children[i], parent: node });
      }
    }
    const order = [forest];
    for (let i = 0; i < order.length; i++) for (const child of order[i].children) order.push(child);
    if (order.length !== nodes.length + 1) fail("cyclic parent hierarchy");
    for (let i = order.length - 1; i >= 0; i--) {
      const node = order[i];
      node.total = node.children.length ? node.children.reduce((sum, child) => sum + child.total, 0) : node === forest ? 0 : node.value;
      node.leaves = node.children.length ? node.children.reduce((sum, child) => sum + child.leaves, 0) : node === forest ? 0 : 1;
      if (!Number.isFinite(node.total)) fail(`node ${node.id}: aggregate value overflow`);
      node.children.sort((a, b) => b.total - a.total);
      node.prefix = [0];
      for (const child of node.children) node.prefix.push(node.prefix[node.prefix.length - 1] + child.total);
      node.positive = node.children.findIndex(child => child.total === 0);
      if (node.positive < 0) node.positive = node.children.length;
    }
    return { root: forest, nodes, byId };
  }

  /** Binary weighted tiling, culled before descending. Rectangles are in CSS pixels. */
  function tiles(node, box, options = {}) {
    const { width = box.w, height = box.h, minArea = 36, maxTiles = 4000, maxDepth = 32, palette = PALETTE } = options;
    const output = [];
    if (!(node.total > 0) || !(box.w > 0 && box.h > 0)) return output;
    // Breadth-first expansion distributes the budget across the forest before adding deep detail.
    const queue = [{ node, ...box, depth: 0, color: node.color || palette[0], colored: !!node.color }];
    let head = 0;
    while (head < queue.length && output.length < maxTiles) {
      const task = queue[head++];
      const { x, y, w, h, depth, color } = task;
      if (x + w <= 0 || y + h <= 0 || x >= width || y >= height || w <= 0 || h <= 0) continue;
      if (task.end !== undefined) {
        const { node: parent, start, end } = task;
        if (end - start === 1) {
          const child = parent.children[start];
          queue.push({ node: child, x, y, w, h, depth,
            color: child.color || (!task.colored && parent.positive > 1 ? palette[start % palette.length] : color),
            colored: task.colored || parent.positive > 1 || !!child.color });
          continue;
        }
        const prefix = parent.prefix, total = prefix[end] - prefix[start], half = prefix[start] + total / 2;
        if (!(total > 0)) continue;
        if (w * h < minArea || output.length + queue.length - head >= maxTiles - 2) {
          output.push({ node: parent, x, y, w, h, depth, color, count: end - start, total });
          continue;
        }
        let lo = start + 1, hi = end - 1;
        while (lo < hi) { const mid = (lo + hi) >>> 1; if (prefix[mid] < half) lo = mid + 1; else hi = mid; }
        let split = lo;
        if (split > start + 1 && Math.abs(prefix[split - 1] - half) < Math.abs(prefix[split] - half)) split--;
        const ratio = (prefix[split] - prefix[start]) / total;
        const a = w >= h ? { x, y, w: w * ratio, h } : { x, y, w, h: h * ratio };
        const b = w >= h ? { x: x + a.w, y, w: w - a.w, h } : { x, y: y + a.h, w, h: h - a.h };
        queue.push({ ...task, ...a, end: split }, { ...task, ...b, start: split });
        continue;
      }
      const current = task.node;
      output.push({ node: current, x, y, w, h, depth, color });
      if (!current.positive || depth >= maxDepth || w * h < minArea || w < 8 || h < 26 || output.length + queue.length - head >= maxTiles) continue;
      queue.push({ node: current, x: x + 1, y: y + 20, w: w - 2, h: h - 21, depth: depth + 1, color, colored: task.colored, start: 0, end: current.positive });
    }
    return output;
  }

  const CSS = `
.ctm{--_ctm-bg:var(--ctm-bg,var(--ui-bg,#0d1117));--_ctm-fg:var(--ctm-fg,var(--ui-hi,#f0f6fc));--_ctm-border:var(--ctm-border,var(--ui-line,#49566b));--_ctm-accent:var(--ctm-accent,var(--ui-accent,#79c0ff));--_ctm-text:var(--ctm-tile-text,var(--ui-hi,#f0f6fc));--_ctm-gap:var(--ctm-gap,var(--_ctm-bg));position:relative;display:flex;flex-direction:column;width:100%;height:100%;min-height:180px;background:var(--_ctm-bg);color:var(--_ctm-fg);font:13px var(--sans,system-ui,sans-serif);overflow:hidden;box-sizing:border-box}
.ctm *{box-sizing:border-box}.ctm button,.ctm input{font:inherit;color:inherit;background:var(--_ctm-bg);border:1px solid var(--_ctm-border);border-radius:10px;padding:6px 10px;min-height:34px}
.ctm button{cursor:pointer;font-weight:600;transition:background .16s,box-shadow .16s}.ctm button:hover:not(:disabled){background:color-mix(in srgb,var(--_ctm-accent) 12%,var(--_ctm-bg));box-shadow:0 2px 8px color-mix(in srgb,var(--_ctm-accent) 15%,transparent)}
.ctm button:disabled{opacity:.45;cursor:default}.ctm :focus-visible{outline:2px solid var(--_ctm-accent);outline-offset:-2px}
.ctm-bar{display:flex;flex-wrap:wrap;gap:5px;padding:10px;flex-shrink:0}.ctm-search{flex:1;min-width:100px;width:150px}.ctm-crumbs{display:flex;gap:4px;overflow:auto;padding:0 10px 8px;flex-shrink:0}
.ctm-crumbs button{white-space:nowrap}.ctm-map{position:relative;flex:1;min-height:0;overflow:hidden}.ctm canvas{display:block;width:100%;height:100%;touch-action:none;cursor:grab}
.ctm-info{padding:10px;min-height:36px;flex-shrink:0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;border-top:1px solid var(--_ctm-border)}
.ctm-results{position:absolute;z-index:2;right:10px;top:54px;max-width:90%;max-height:50%;overflow:auto;background:var(--_ctm-bg);padding:6px;border:1px solid var(--_ctm-border);border-radius:12px;box-shadow:0 8px 32px #0002}
.ctm-results button{display:block;width:100%;text-align:left}.ctm-results[hidden]{display:none}
.ctm-sr{position:absolute;width:1px;height:1px;padding:0;overflow:hidden;clip-path:inset(50%);white-space:nowrap}
.ctm-sr:focus-within{z-index:3;inset:auto 6px 36px;width:calc(100% - 12px);height:auto;max-height:50%;overflow:auto;clip-path:none;white-space:normal;padding:6px;background:var(--_ctm-bg);border:1px solid var(--_ctm-border)}.ctm-sr button{display:block;width:100%;text-align:left}
.ctm-fs{position:fixed;inset:0;z-index:2147483000;background:var(--ctm-bg,#0d1117)}
.ctm-tip{position:absolute;z-index:4;pointer-events:none;width:290px;max-width:calc(100% - 20px);max-height:calc(100% - 20px);overflow:auto;padding:14px;border:1px solid var(--_ctm-border);border-radius:14px;background:var(--ctm-tooltip-bg,var(--_ctm-bg));color:var(--_ctm-fg);box-shadow:0 10px 40px #0003;backdrop-filter:blur(16px);font-size:12px;line-height:1.5;overflow-wrap:anywhere}
.ctm-tip[hidden]{display:none}.ctm-tip strong{font-size:15px;display:block}.ctm-tip p{margin:4px 0 10px;opacity:.8}.ctm-tip dl{display:grid;grid-template-columns:1fr 1fr;gap:5px 12px;margin:0}.ctm-tip dt{opacity:.75}.ctm-tip dd{margin:0;text-align:right;font-weight:600}.ctm-tip small{display:block;margin-top:10px;color:var(--_ctm-accent)}
@media(prefers-reduced-motion:reduce){.ctm *{transition:none!important}}
`;

  function ui() {
    if (typeof root.CracktroDeck?.h !== "function") fail("load engine/runtime.js before creating a viewer");
    return root.CracktroDeck;
  }

  function view(container, input, options = {}) {
    const { h } = ui(), doc = container.ownerDocument;
    const model = normalize(input);
    if (!doc.getElementById("cracktro-treemap-css")) doc.head.appendChild(h("style", { id: "cracktro-treemap-css", textContent: CSS }));
    const canvas = h("canvas", { tabIndex: 0, role: "img", "aria-label": "Treemap. Drag to pan, wheel to zoom. Use the node list to navigate with a keyboard." });
    const ctx = canvas.getContext("2d");
    if (!ctx) fail("Canvas 2D is unavailable");
    const bar = h("div", { class: "ctm-bar", role: "toolbar", "aria-label": "Treemap navigation" });
    const crumbs = h("nav", { class: "ctm-crumbs", "aria-label": "Treemap path" });
    const results = h("div", { class: "ctm-results", hidden: true, "aria-label": "Search results" });
    const info = h("div", { class: "ctm-info", role: "status", "aria-live": "polite" });
    const tooltip = h("div", { class: "ctm-tip", role: "tooltip", id: `cracktro-treemap-tip-${++tooltipId}`, hidden: true });
    const nodeList = h("div", { class: "ctm-sr", "aria-label": "Nodes in current branch" });
    const host = h("div", { class: "ctm", "aria-label": options.label || "Hierarchical treemap" },
      bar, crumbs, h("div", { class: "ctm-map" }, canvas), results, nodeList, info, tooltip);
    // Keep an inherited-style probe in the slide when the real viewer moves to body for full screen.
    const themeProbe = h("span", { class: "ctm", "aria-hidden": "true", style: "display:none" });
    const icons = new Map(), aw = ui().aw;
    for (const node of model.nodes) if (node.icon && !icons.has(node.icon)) {
      if (!Object.hasOwn(aw?.icons || {}, node.icon)) fail(`node ${node.id}: unknown Octicon ${node.icon}`);
      icons.set(node.icon, { paths: aw.icons[node.icon].map(path => new root.Path2D(path)), scale: 1 / aw.grid(node.icon) });
    }
    container.append(host, themeProbe);
    let current = model.root, selected = null, camera = { x: 0, y: 0, k: 1 }, history = [null], cursor = 0;
    let width = 1, height = 1, drawn = [], frame = 0, destroyed = false, overlay = null, marker = null, returnFocus = null;
    let entrance = null, hovered = null, cameraMotion = null, tooltipTarget = null, tooltipTile = null, holdTimer = 0;
    const listeners = [];
    const on = (el, event, fn, opts) => { el.addEventListener(event, fn, opts); listeners.push(() => el.removeEventListener(event, fn, opts)); };
    const button = (text, label, action, parent = bar) => {
      const b = h("button", { type: "button", title: label, "aria-label": label }, text);
      on(b, "click", action); parent.appendChild(b); return b;
    };
    const backButton = button("Back", "Back (Alt+Left)", () => travel(-1));
    const forwardButton = button("Forward", "Forward (Alt+Right)", () => travel(1));
    const upButton = button("Up", "Parent branch (Backspace)", () => focus(current.parent));
    button("Home", "Whole forest (Home)", () => focus(null));
    button("-", "Zoom out (-)", () => zoom(1 / 1.5));
    button("+", "Zoom in (+)", () => zoom(1.5));
    button("Fit", "Fit current branch (0)", () => fit());
    const fullButton = button("Full screen", "Toggle full screen (F)", () => fullscreen(!overlay));
    const search = h("input", { class: "ctm-search", type: "search", placeholder: "Find node (/)", "aria-label": "Find a node by label or id", maxLength: 200 });
    bar.appendChild(search);
    const formatValue = (value, node) => options.formatValue ? options.formatValue(value, node) : value.toLocaleString();
    const summary = node => `${node.label}: ${formatValue(node.total, node)} (${node.leaves.toLocaleString()} ${options.leafLabel || "leaves"})`;
    const announce = () => { info.textContent = `${summary(selected || current)}${current.total === 0 ? ". No positive values to display." : ""}`; };
    const schedule = () => { if (!frame && !destroyed) frame = root.requestAnimationFrame(draw); };
    const reducedMotion = () => options.motion === false || ui().reducedMotion();
    function hideTooltip() {
      tooltip.hidden = true; tooltipTile = null;
      tooltipTarget?.removeAttribute("aria-describedby"); tooltipTarget = null;
    }
    function showTooltip(tile, point, target = canvas) {
      if (!tile) { hideTooltip(); return; }
      if (tooltipTarget !== target) tooltipTarget?.removeAttribute("aria-describedby");
      tooltipTarget = target; target.setAttribute("aria-describedby", tooltip.id);
      if (tooltipTile?.node !== tile.node || tooltipTile?.count !== tile.count || tooltipTile?.total !== tile.total) {
        const node = tile.node, value = tile.count ? tile.total : node.total;
        const parent = node === model.root ? null : model.byId.get(node.parent);
        const percentage = total => total > 0 ? `${(value / total * 100).toLocaleString(undefined, { maximumFractionDigits: 2 })}%` : "0%";
        const fields = [
          [options.valueLabel || "Value", formatValue(value, node)],
          ["Of current view", percentage(current.total)],
          [tile.count ? "Grouped children" : "Direct children", (tile.count || node.children.length).toLocaleString()],
        ];
        if (!tile.count) {
          fields.push([options.leafLabel || "Leaves", node.leaves.toLocaleString()]);
          if (parent) fields.push(["Of parent", percentage(parent.total)]);
        }
        if (node.data && typeof node.data === "object") {
          const entries = Object.entries(node.data).filter(([, value]) => ["string", "number", "boolean"].includes(typeof value));
          for (const [label, value] of entries.slice(0, 8)) fields.push([label, String(value)]);
          if (entries.length > 8) fields.push(["Additional fields", String(entries.length - 8)]);
        }
        tooltip.replaceChildren(
          h("strong", {}, tile.count ? `${tile.count.toLocaleString()} nodes in ${node.label}` : node.label),
          h("p", {}, node.id ?? "Whole forest"),
          h("dl", {}, ...fields.flatMap(([label, value]) => [h("dt", {}, label), h("dd", {}, value)])),
          h("small", {}, tile.count ? "Click to zoom into this group." : node.children.length ? "Click to explore this branch." : "Click to select this leaf."));
        tooltipTile = tile;
      }
      tooltip.hidden = false;
      const rect = host.getBoundingClientRect(), sx = host.clientWidth / rect.width, sy = host.clientHeight / rect.height;
      const x = (point.x - rect.left) * sx, y = (point.y - rect.top) * sy;
      tooltip.style.left = `${clamp(x + 16, 10, Math.max(10, host.clientWidth - tooltip.offsetWidth - 10))}px`;
      tooltip.style.top = `${clamp(y + 16, 10, Math.max(10, host.clientHeight - tooltip.offsetHeight - 10))}px`;
    }
    function describeButton(button, node) {
      button.addEventListener("focus", () => {
        const rect = button.getBoundingClientRect();
        showTooltip({ node }, { x: rect.right, y: rect.top }, button);
      });
      button.addEventListener("blur", () => { if (tooltipTarget === button) hideTooltip(); });
    }
    function animateEntry() {
      entrance?.cancel(); entrance = null;
      if (!reducedMotion()) entrance = canvas.animate(
        [{ opacity: .2, transform: "translateY(8px) scale(.99)" }, { opacity: 1, transform: "translateY(0) scale(1)" }],
        { duration: 380, easing: "cubic-bezier(.16,1,.3,1)" });
    }
    function cameraFrame() {
      if (!cameraMotion || reducedMotion()) { cameraMotion = null; return camera; }
      const t = clamp((root.performance.now() - cameraMotion.start) / 220, 0, 1), ease = 1 - (1 - t) ** 3;
      const from = cameraMotion.from;
      if (t === 1) { cameraMotion = null; return camera; }
      return { x: from.x + (camera.x - from.x) * ease, y: from.y + (camera.y - from.y) * ease, k: from.k + (camera.k - from.k) * ease };
    }
    function moveCamera(next, animate = true) {
      const from = cameraFrame();
      camera = next;
      cameraMotion = animate && !reducedMotion() ? { from, start: root.performance.now() } : null;
      schedule();
    }
    function draw() {
      frame = 0;
      if (destroyed) return;
      ctx.clearRect(0, 0, width, height);
      const style = root.getComputedStyle(overlay ? themeProbe : host);
      const accent = style.getPropertyValue("--_ctm-accent").trim(), bg = style.getPropertyValue("--_ctm-bg").trim();
      const palette = PALETTE.map((_, i) => style.getPropertyValue(`--ctm-color-${i}`).trim() ||
        `color-mix(in srgb, ${accent} ${35 + i * 7}%, ${bg})`);
      const text = style.getPropertyValue("--_ctm-text").trim(), gap = style.getPropertyValue("--_ctm-gap").trim();
      const radiusToken = parseFloat(style.getPropertyValue("--ctm-radius"));
      const radius = Number.isFinite(radiusToken) ? Math.max(0, radiusToken) : 8;
      if (overlay) {
        for (const [key, value] of Object.entries({ bg, fg: style.getPropertyValue("--_ctm-fg"), border: style.getPropertyValue("--_ctm-border"), accent })) overlay.style.setProperty(`--ctm-${key}`, value);
        overlay.style.setProperty("--ctm-tooltip-bg", style.getPropertyValue("--ctm-tooltip-bg").trim() || bg);
        overlay.style.setProperty("--sans", style.fontFamily);
      }
      const visible = cameraFrame();
      drawn = tiles(current, { x: visible.x, y: visible.y, w: width * visible.k, h: height * visible.k }, { width, height, palette });
      ctx.textBaseline = "top";
      for (const tile of drawn) {
        const { x, y, w, h: th, node } = tile;
        ctx.beginPath(); ctx.roundRect(x + 1, y + 1, Math.max(0, w - 2), Math.max(0, th - 2), Math.min(radius, Math.max(0, w - 2) / 2, Math.max(0, th - 2) / 2));
        ctx.fillStyle = tile.color; ctx.fill();
        ctx.strokeStyle = gap; ctx.lineWidth = 1.5; ctx.stroke();
        if (w >= 40 && th >= 18) {
          ctx.font = `${node.children.length && !tile.count ? "600" : "400"} 12px ${style.fontFamily}`;
          ctx.save(); ctx.beginPath(); ctx.rect(x + 3, y + 2, w - 6, Math.min(18, th - 2)); ctx.clip();
          ctx.fillStyle = text;
          let offset = 6;
          if (node.icon && !tile.count && w > 50) {
            const icon = icons.get(node.icon);
            ctx.save(); ctx.translate(x + 6, y + 3); ctx.scale(14 * icon.scale, 14 * icon.scale);
            for (const path of icon.paths) ctx.fill(path);
            ctx.restore();
            offset = 23;
          }
          ctx.fillText(tile.count ? `${tile.count} nodes` : node.label, x + offset, y + 4); ctx.restore();
        }
      }
      for (const node of [hovered, selected]) if (node) {
        const tile = drawn.find(t => t.node === node && !t.count);
        if (tile) {
          ctx.strokeStyle = accent; ctx.lineWidth = node === selected ? 3 : 2;
          ctx.beginPath(); ctx.roundRect(tile.x + 2, tile.y + 2, Math.max(0, tile.w - 4), Math.max(0, tile.h - 4), Math.min(radius, Math.max(0, tile.w - 4) / 2, Math.max(0, tile.h - 4) / 2)); ctx.stroke();
        }
      }
      if (cameraMotion) schedule();
    }
    function resize() {
      hideTooltip();
      const w = Math.max(1, canvas.clientWidth), hh = Math.max(1, canvas.clientHeight);
      cameraMotion = null;
      camera.x *= w / width; camera.y *= hh / height; width = w; height = hh;
      const dpr = Math.min(root.devicePixelRatio || 1, 2);
      canvas.width = Math.round(width * dpr); canvas.height = Math.round(height * dpr);
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0); schedule();
    }
    function fit(animate = true) { hideTooltip(); moveCamera({ x: 0, y: 0, k: 1 }, animate); }
    function zoom(factor, x = width / 2, y = height / 2) {
      hideTooltip();
      if (!Number.isFinite(factor) || factor <= 0) fail("zoom factor must be positive and finite");
      const k = clamp(camera.k * factor, 1, 65536), ratio = k / camera.k;
      moveCamera({ x: x - (x - camera.x) * ratio, y: y - (y - camera.y) * ratio, k });
    }
    function refresh() {
      hideTooltip();
      backButton.disabled = cursor === 0; forwardButton.disabled = cursor === history.length - 1; upButton.disabled = current === model.root;
      // These short-lived controls do not retain event listeners in the viewer's lifecycle registry.
      crumbs.replaceChildren(); nodeList.replaceChildren();
      const path = [];
      for (let node = current; node; node = node === model.root ? null : model.byId.get(node.parent)) path.push(node);
      const addNodeButton = (parent, node, text) => {
        const b = h("button", { type: "button" }, text);
        b.addEventListener("click", () => focus(node.id)); describeButton(b, node); parent.appendChild(b);
      };
      const ordered = path.reverse();
      const shown = ordered.length > 12 ? [ordered[0], ...ordered.slice(-11)] : ordered;
      for (const node of shown) addNodeButton(crumbs, node, node.label);
      for (const node of current.children.slice(0, 100)) addNodeButton(nodeList, node, summary(node));
      if (current.children.length > 100) nodeList.appendChild(h("p", {}, "First 100 children. Search to reach any other node."));
      announce(); schedule();
    }
    function focus(id, record = true) {
      if (destroyed) return;
      const node = model.byId.get(id == null ? null : String(id));
      if (!node) fail(`unknown node ${id}`);
      if (node !== current && record) { history.splice(cursor + 1); history.push(node.id); cursor++; }
      current = node; selected = hovered = null; results.hidden = true; fit(false); refresh(); animateEntry();
    }
    function travel(delta) {
      const next = cursor + delta;
      if (next < 0 || next >= history.length) return;
      cursor = next; focus(history[cursor], false);
    }
    function find(query, limit = 50) {
      if (!Number.isInteger(limit) || limit < 1) fail("search limit must be a positive integer");
      const q = String(query).trim().toLowerCase(), matches = [];
      if (!q) return matches;
      for (const node of model.nodes) {
        if (node.label.toLowerCase().includes(q) || node.id.toLowerCase().includes(q)) matches.push(node);
        if (matches.length >= limit) break;
      }
      return matches;
    }
    on(search, "input", () => {
      const matches = find(search.value);
      results.replaceChildren(); results.hidden = !search.value.trim();
      for (const node of matches) {
        const b = h("button", { type: "button" }, `${node.label} [${node.id}]`);
        b.addEventListener("click", () => { focus(node.id); canvas.focus(); }); describeButton(b, node); results.appendChild(b);
      }
      if (!matches.length) results.appendChild(h("p", {}, "No matching nodes."));
      info.textContent = `${matches.length}${matches.length === 50 ? "+" : ""} matches. Tab to browse results.`;
    });
    const position = e => {
      const r = canvas.getBoundingClientRect();
      return { x: (e.clientX - r.left) * width / r.width, y: (e.clientY - r.top) * height / r.height };
    };
    const pick = p => {
      for (let i = drawn.length - 1; i >= 0; i--) {
        const t = drawn[i];
        if (p.x >= t.x && p.x < t.x + t.w && p.y >= t.y && p.y < t.y + t.h) return t;
      }
      return null;
    };
    on(canvas, "wheel", e => {
      e.preventDefault(); const p = position(e);
      zoom(Math.exp(-clamp(e.deltaY * (e.deltaMode ? 16 : 1), -500, 500) * .002), p.x, p.y);
    }, { passive: false });
    const pointers = new Map();
    let gesture = null, moved = false;
    const rebase = () => {
      const ps = [...pointers.values()];
      gesture = ps.length ? { camera: { ...camera }, center: ps.length > 1 ? { x: (ps[0].x + ps[1].x) / 2, y: (ps[0].y + ps[1].y) / 2 } : ps[0],
        distance: ps.length > 1 ? Math.hypot(ps[1].x - ps[0].x, ps[1].y - ps[0].y) : 0 } : null;
    };
    on(canvas, "pointerdown", e => {
      if (e.button !== 0) return;
      hideTooltip(); root.clearTimeout(holdTimer);
      camera = cameraFrame(); cameraMotion = null;
      canvas.focus(); canvas.setPointerCapture(e.pointerId);
      if (!pointers.size) moved = false; else moved = true;
      pointers.set(e.pointerId, position(e)); rebase();
      if (e.pointerType === "touch" && pointers.size === 1) holdTimer = root.setTimeout(() => {
        moved = true;
        showTooltip(pick(position(e)), { x: e.clientX, y: e.clientY });
      }, 450);
    });
    on(canvas, "pointermove", e => {
      const p = position(e);
      if (!pointers.has(e.pointerId)) {
        const tile = pick(p);
        if (e.pointerType !== "touch") showTooltip(tile, { x: e.clientX, y: e.clientY });
        if (hovered !== tile?.node) { hovered = tile?.node || null; schedule(); }
        return;
      }
      pointers.set(e.pointerId, p);
      const ps = [...pointers.values()], center = ps.length > 1 ? { x: (ps[0].x + ps[1].x) / 2, y: (ps[0].y + ps[1].y) / 2 } : p;
      const ratio = ps.length > 1 && gesture.distance > 0 ? Math.hypot(ps[1].x - ps[0].x, ps[1].y - ps[0].y) / gesture.distance : 1;
      const k = clamp(gesture.camera.k * ratio, 1, 65536), scale = k / gesture.camera.k;
      const dx = center.x - gesture.center.x, dy = center.y - gesture.center.y;
      if (Math.abs(dx) + Math.abs(dy) > 4 || ps.length > 1) moved = true;
      if (!moved) return;
      root.clearTimeout(holdTimer); hideTooltip();
      camera = { x: center.x - (gesture.center.x - gesture.camera.x) * scale, y: center.y - (gesture.center.y - gesture.camera.y) * scale, k }; schedule();
    });
    const endPointer = (e, activate) => {
      root.clearTimeout(holdTimer);
      if (!pointers.has(e.pointerId)) return;
      pointers.delete(e.pointerId); rebase();
      if (canvas.hasPointerCapture(e.pointerId)) canvas.releasePointerCapture(e.pointerId);
      if (activate && !moved) {
        const p = position(e), tile = pick(p), node = tile?.node || null;
        if (tile?.count) zoom(4, p.x, p.y);
        else if (node?.children.length && node !== current) focus(node.id);
        else { selected = node; announce(); schedule(); options.onSelect?.(node); }
      }
    };
    on(canvas, "pointerup", e => endPointer(e, true));
    on(canvas, "dblclick", e => { const p = position(e); zoom(2, p.x, p.y); });
    on(canvas, "pointercancel", e => { endPointer(e, false); hideTooltip(); });
    on(canvas, "pointerleave", e => { hovered = null; if (e.pointerType !== "touch") hideTooltip(); schedule(); });
    on(canvas, "contextmenu", e => { if (!tooltip.hidden) e.preventDefault(); });
    on(canvas, "lostpointercapture", e => { root.clearTimeout(holdTimer); pointers.delete(e.pointerId); rebase(); });
    function fullscreen(on) {
      if (destroyed || !!on === !!overlay) return !!overlay;
      if (on) {
        returnFocus = doc.activeElement;
        const cs = root.getComputedStyle(host);
        overlay = h("div", { class: "ctm-fs", role: "dialog", "aria-modal": "true", "aria-label": "Treemap full screen" });
        for (const token of ["--ui-bg", "--ui-fg", "--ui-border", "--ui-accent", "--sans", "--ctm-bg", "--ctm-fg"]) {
          const value = cs.getPropertyValue(token); if (value) overlay.style.setProperty(token, value);
        }
        marker = doc.createComment("cracktro-treemap"); host.before(marker);
        overlay.appendChild(host); doc.body.appendChild(overlay); canvas.focus();
      } else {
        marker.replaceWith(host); marker = null; overlay.remove(); overlay = null;
        if (returnFocus?.isConnected) returnFocus.focus({ preventScroll: true });
        returnFocus = null;
      }
      fullButton.textContent = overlay ? "Exit full screen" : "Full screen";
      fullButton.setAttribute("aria-pressed", String(!!overlay)); resize(); return !!overlay;
    }
    on(host, "keydown", e => {
      e.stopPropagation();
      if (e.key === "Escape") {
        e.preventDefault();
        if (!tooltip.hidden) hideTooltip();
        else if (!results.hidden) { results.hidden = true; search.focus(); }
        else fullscreen(false);
        return;
      }
      if (overlay && e.key === "Tab") {
        const all = [...host.querySelectorAll("button:not(:disabled),input,select,canvas")].filter(el => !el.closest("[hidden]"));
        const first = all[0], last = all[all.length - 1];
        if (e.shiftKey && doc.activeElement === first) { e.preventDefault(); last.focus(); }
        else if (!e.shiftKey && doc.activeElement === last) { e.preventDefault(); first.focus(); }
        return;
      }
      if (["INPUT", "SELECT"].includes(e.target.tagName) || e.ctrlKey || e.metaKey) return;
      let handled = true;
      if (e.altKey && e.key === "ArrowLeft") travel(-1);
      else if (e.altKey && e.key === "ArrowRight") travel(1);
      else if (e.altKey) handled = false;
      else if (e.key === "+" || e.key === "=") zoom(1.5);
      else if (e.key === "-") zoom(1 / 1.5);
      else if (e.key === "0") fit();
      else if (e.key === "Home") focus(null);
      else if (e.key === "Backspace") focus(current.parent);
      else if (e.key.toLowerCase() === "f") fullscreen(!overlay);
      else if (e.key === "/") search.focus();
      else if (e.key.startsWith("Arrow")) {
        camera.x += e.key === "ArrowLeft" ? 60 : e.key === "ArrowRight" ? -60 : 0;
        camera.y += e.key === "ArrowUp" ? 60 : e.key === "ArrowDown" ? -60 : 0; schedule();
      } else handled = false;
      if (handled) { hideTooltip(); e.preventDefault(); }
    });
    // Keep wheel and pointer input from becoming deck gestures.
    for (const event of ["wheel", "pointerdown", "pointerup", "touchstart", "touchmove", "touchend"]) on(host, event, e => e.stopPropagation());
    const observer = new root.ResizeObserver(resize); observer.observe(canvas);
    const themeObserver = new root.MutationObserver(() => {
      if (reducedMotion()) { entrance?.cancel(); entrance = null; }
      schedule();
    });
    for (let ancestor = container; ancestor; ancestor = ancestor.parentElement) {
      themeObserver.observe(ancestor, { attributes: true, attributeFilter: ["style", "class", "data-skin", "data-scheme"] });
    }
    refresh(); resize(); animateEntry();
    const api = {
      el: host, model, focus, back: () => travel(-1), forward: () => travel(1), up: () => focus(current.parent),
      home: () => focus(null), fit, zoom, find, fullscreen,
      isFullscreen: () => !!overlay, current: () => current.id, camera: () => ({ ...camera }),
      stats: () => ({ nodes: model.nodes.length, drawn: drawn.length }),
      cancel() {
        root.clearTimeout(holdTimer); hideTooltip();
        root.cancelAnimationFrame(frame); frame = 0; cameraMotion = null;
        entrance?.cancel(); entrance = null; draw();
      },
      destroy() {
        if (destroyed) return;
        fullscreen(false); destroyed = true; observer.disconnect(); themeObserver.disconnect();
        root.cancelAnimationFrame(frame); root.clearTimeout(holdTimer); entrance?.cancel(); for (const remove of listeners) remove();
        pointers.clear(); host.remove(); themeProbe.remove();
      },
    };
    if (options.focus != null) focus(options.focus);
    if (options.screen) fullscreen(true);
    return api;
  }

  function slide(options) {
    if (!options?.id || options.data == null) fail("slide requires id and data");
    const { h } = ui();
    const el = h(options.embed ? "div" : "section", {
      class: options.embed ? "ctm-embed" : "slide ctm-slide",
      style: "position:relative;width:100%;height:100%;",
    });
    let viewer = null;
    return {
      id: options.id, group: options.group || "treemap", el, notes: options.notes, reading: options.reading,
      get viewer() { return viewer; },
      enter() {
        viewer ||= view(el, options.data, { ...options, screen: false, label: options.title });
        if (options.screen) viewer.fullscreen(true);
      },
      leave() { viewer?.fullscreen(false); viewer?.cancel(); },
      destroy() { viewer?.destroy(); viewer = null; },
    };
  }

  return { normalize, tiles, view, slide };
});
