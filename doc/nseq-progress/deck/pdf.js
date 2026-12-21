// Cracktro slide rendering and PDF export: window.CracktroPdf, loaded by runtime.js on demand.
// Dependency-free, no network beyond the deck's own fonts and images:
// - picture(el) draws live DOM as one frame: every element's computed style is inlined into an SVG <foreignObject>
//   (motion dropped, pseudo-elements kept), canvases become images, and fonts and images become data URLs, so the
//   SVG image needs nothing outside itself;
// - jpeg(canvas) encodes a composed page;
// - build(pages) writes the JPEG pages, a title and an outline (one bookmark per slide) into one PDF file.
(() => {
  const XHTML = "http://www.w3.org/1999/xhtml",
    SVGNS = "http://www.w3.org/2000/svg";
  // never inlined: motion (a picture is one frame), interaction, and custom properties (values arrive resolved)
  const SKIP = /^(--|animation|transition|view-transition|will-change|cursor|pointer-events|user-select|-webkit-user-select|-webkit-user-drag|-webkit-tap-highlight|touch-action|caret|scroll|overscroll|content-visibility|contain-intrinsic)/;
  // user-agent rules in relative units (h1 2em, b bolder, p margins in em) resolve against the clone's parents, so these
  // are always written, even when they match the defaults
  const ALWAYS = new Set(["font-size", "font-weight", "line-height", ...["top", "right", "bottom", "left"].flatMap(s => [`margin-${s}`, `padding-${s}`])]);
  const DROP = new Set(["script", "style", "noscript", "template", "dialog", "iframe", "video", "audio", "object", "embed"]);

  // A shadow tree isolates probes from deck selectors without navigating an iframe
  // (embedded WebKit can block about:srcdoc). Reset inherited styles inside it too.
  /** @type {HTMLDivElement | null} */
  let sandbox = null;
  const defaults = new Map();
  /** @param {CSSStyleDeclaration} cs */
  const read = cs => {
    const m = new Map();
    for (let i = 0; i < cs.length; i++) m.set(cs[i], cs.getPropertyValue(cs[i]));
    return m;
  };
  /** @returns {Map<string, string>} */
  const defaultsOf = (ns, tag) => {
    const key = `${ns} ${tag}`;
    let d = defaults.get(key);
    if (d) return d;
    // A quirks-mode deck cannot supply standards-mode defaults; inline all its styles instead.
    if (document.compatMode !== "CSS1Compat") return new Map();
    if (!sandbox?.isConnected) {
      const host = document.createElement("div");
      host.setAttribute("aria-hidden", "true");
      host.style.cssText = "position:fixed;left:-10000px;top:0;opacity:0;pointer-events:none";
      sandbox = document.createElement("div");
      sandbox.style.cssText = "all:initial;direction:ltr;display:block;width:400px";
      host.attachShadow({ mode: "closed" }).append(sandbox);
      document.body.append(host);
    }
    const probe = document.createElementNS(ns || XHTML, tag),
      host = ns === SVGNS && tag !== "svg" ? sandbox.appendChild(document.createElementNS(SVGNS, "svg")) : sandbox;
    host.append(probe);
    d = read(getComputedStyle(probe));
    (host === sandbox ? probe : host).remove();
    defaults.set(key, d);
    return d;
  };

  // url(...) values: a fragment of this page (a gradient, clip path or marker) becomes local to the picture; any other
  // URL is collected, fetched and swapped for a data URL in the serialized markup
  const page = () => location.href.split("#")[0];
  const fixUrls = (v, urls) =>
    v.replace(/url\((["']?)(.*?)\1\)/g, (all, q, u) => {
      if (u.startsWith("data:")) return all;
      const hash = u.indexOf("#");
      if (hash === 0 || (hash > 0 && u.slice(0, hash) === page())) return `url("${u.slice(hash)}")`;
      const abs = new URL(u, document.baseURI).href;
      urls.add(abs);
      return `url("${abs}")`;
    });
  const styleText = (m, def, par, urls) => {
    let out = "";
    for (const [p, v] of m) {
      if (SKIP.test(p) || (p === "d" && v.startsWith("path("))) continue;
      if (!ALWAYS.has(p) && v === def.get(p) && (!par || v === par.get(p))) continue;
      out += `${p}:${v.includes("url(") ? fixUrls(v, urls) : v};`;
    }
    return out;
  };

  /** @typedef {{ urls: Set<string>, css: string, n: number, raster: number, skip?: (el: Element) => boolean }} Ctx */
  /**
   * @param {Node} src
   * @param {Map<string, string> | null} par computed values of the parent (null for the root)
   * @param {Ctx} ctx
   * @returns {Node | null}
   */
  function clone(src, par, ctx) {
    if (src.nodeType === Node.TEXT_NODE) return document.createTextNode(/** @type {Text} */ src.data);
    if (src.nodeType !== Node.ELEMENT_NODE) return null;
    const el = /** @type {Element} */ src,
      ns = el.namespaceURI,
      tag = el.localName;
    if (DROP.has(tag) || ctx.skip?.(el)) return null;
    const cs = getComputedStyle(el);
    if (ns === XHTML && cs.display === "none") return null;
    const m = read(cs);
    /** @type {Element} */
    let out;
    if (tag === "canvas") {
      out = document.createElementNS(XHTML, "img");
      ctx.raster++;
      try {
        out.setAttribute("src", /** @type {HTMLCanvasElement} */ el.toDataURL());
      } catch {}
    } else out = /** @type {Element} */ el.cloneNode(false);
    let style = styleText(m, defaultsOf(ns, tag), par, ctx.urls);
    if (tag === "canvas") style += `width:${m.get("width")};height:${m.get("height")};`;
    out.setAttribute("style", style);
    if (tag === "img") {
      const img = /** @type {HTMLImageElement} */ el,
        u = img.currentSrc || img.src;
      out.removeAttribute("srcset");
      out.removeAttribute("loading");
      if (u && !u.startsWith("data:")) {
        ctx.urls.add(u);
        out.setAttribute("src", u);
      }
    } else if (ns === SVGNS && tag === "image") {
      const u = el.getAttribute("href") || el.getAttribute("xlink:href");
      if (u && !u.startsWith("data:")) {
        const abs = new URL(u, document.baseURI).href;
        ctx.urls.add(abs);
        out.removeAttribute("xlink:href");
        out.setAttribute("href", abs);
      }
    } else if (tag === "input" || tag === "textarea") out.setAttribute("value", /** @type {HTMLInputElement} */ el.value);
    for (const pe of ["before", "after"]) {
      const pcs = getComputedStyle(el, `::${pe}`),
        content = pcs.getPropertyValue("content");
      if (!content || content === "none" || content === "normal") continue;
      const id = ctx.n++;
      out.setAttribute(`data-pdf-${pe}`, String(id));
      ctx.css += `[data-pdf-${pe}="${id}"]::${pe}{${styleText(read(pcs), defaultsOf(XHTML, "span"), m, ctx.urls)}}`;
    }
    for (const child of el.childNodes) {
      const c = clone(child, m, ctx);
      if (c) out.append(c);
    }
    return out;
  }

  // data URLs, fetched once per export (fonts and images are the deck's own files; a failure leaves the URL, so that
  // image or face falls back instead of failing the export)
  const cache = new Map();
  /** @param {string} url @returns {Promise<string | null>} */
  const dataUrl = url => {
    if (!cache.has(url))
      cache.set(
        url,
        fetch(url)
          .then(r => (r.ok ? r.blob() : Promise.reject(new Error(String(r.status)))))
          .then(
            b =>
              new Promise((ok, no) => {
                const fr = new FileReader();
                fr.onload = () => ok(String(fr.result));
                fr.onerror = no;
                fr.readAsDataURL(b);
              })
          )
          .catch(() => {
            cache.delete(url);
            return null;
          })
      );
    return cache.get(url);
  };
  // the page's @font-face rules with their files inlined: an SVG image may not load fonts by URL
  let faces = null;
  const fontCss = () =>
    (faces ??= (async () => {
      const rules = [];
      const walk = (list, base) => {
        for (const r of list) {
          if (r instanceof CSSFontFaceRule) rules.push({ text: r.cssText, base });
          else if (r instanceof CSSImportRule && r.styleSheet) walk(safeRules(r.styleSheet), r.styleSheet.href || base);
        }
      };
      for (const sheet of document.styleSheets) walk(safeRules(sheet), sheet.href || document.baseURI);
      const out = await Promise.all(
        rules.map(async ({ text, base }) => {
          const urls = [...text.matchAll(/url\((["']?)(.*?)\1\)/g)];
          for (const [all, , u] of urls) {
            if (u.startsWith("data:")) continue;
            const d = await dataUrl(new URL(u, base).href);
            if (d) text = text.replace(all, `url("${d}")`);
          }
          return text;
        })
      );
      return out.join("\n");
    })());
  /** @param {CSSStyleSheet} s */
  const safeRules = s => {
    try {
      return s.cssRules;
    } catch {
      return [];
    }
  };

  const replaceCssUrls = (value, replacements) =>
    value.replace(/url\((["']?)(.*?)\1\)/g, (all, _quote, url) => {
      const data = replacements.get(url);
      return data ? `url("${data}")` : all;
    });
  /**
   * Draws `el` as one frame at width x height (stage units): its current computed styles, so finish or hold its
   * animations first. `skip` drops elements (and their subtrees) from the picture.
   * @param {Element} el
   * @param {{ width: number, height: number, skip?: (el: Element) => boolean }} opts
   * @returns {Promise<HTMLImageElement>}
   */
  async function picture(el, { width, height, skip }) {
    /** @type {Ctx} */
    const ctx = { urls: new Set(), css: "", n: 0, raster: 0, skip };
    const root = /** @type {Element} */ (clone(el, null, ctx));
    root.setAttribute("style", `${root.getAttribute("style")}position:absolute;left:0;top:0;right:auto;bottom:auto;margin:0;width:${width}px;height:${height}px;transform:none;visibility:visible;`);
    const wrap = document.createElementNS(XHTML, "div");
    wrap.setAttribute("style", `position:relative;width:${width}px;height:${height}px;overflow:hidden;margin:0`);
    const style = document.createElementNS(XHTML, "style");
    wrap.append(style, root);
    // url(#id) and href="#id" references to definitions outside the element (a shared sprite or gradient) ride along
    const refs = new Set();
    for (const node of [root, ...root.querySelectorAll("*")]) {
      for (const attr of node.attributes) {
        if ((attr.name === "href" || attr.name === "xlink:href") && attr.value.startsWith("#")) refs.add(attr.value.slice(1));
        for (const [, , url] of attr.value.matchAll(/url\((["']?)(.*?)\1\)/g)) {
          if (url.startsWith("#")) refs.add(url.slice(1));
        }
      }
    }
    const defs = [];
    for (const id of refs) {
      let found = null;
      try {
        found = root.querySelector(`#${CSS.escape(id)}`);
      } catch {}
      const src = !found && document.getElementById(id);
      const c = src && clone(src, null, ctx);
      if (c) defs.push(c);
    }
    if (defs.length) {
      const svg = document.createElementNS(SVGNS, "svg");
      svg.setAttribute("style", "position:absolute;width:0;height:0;overflow:hidden");
      svg.append(document.createElementNS(SVGNS, "defs"));
      svg.firstChild.append(...defs);
      wrap.append(svg);
    }
    style.textContent = `${await fontCss()}\n*,*::before,*::after{animation:none!important;transition:none!important}\n${ctx.css}`;
    const replacements = new Map();
    for (const u of ctx.urls) {
      const d = await dataUrl(u);
      if (d) replacements.set(u, d);
    }
    for (const node of [wrap, ...wrap.querySelectorAll("*")]) {
      // Never publish an empty frame with only its disclosure left behind.
      if (node.localName === "img" && !replacements.has(node.getAttribute("src"))) {
        const frame = node.closest("[data-ct-image]");
        if (frame) throw new Error(`could not embed image "${frame.getAttribute("data-ct-image")}"; serve the deck over HTTP and check the asset`);
      }
      for (const attr of [...node.attributes]) {
        const data = replacements.get(attr.value);
        if (data && ["src", "href", "xlink:href"].includes(attr.name)) node.setAttribute(attr.name, data);
        else if (attr.name === "style") node.setAttribute("style", replaceCssUrls(attr.value, replacements));
      }
      if (node.namespaceURI === XHTML && node.localName === "style") {
        node.textContent = replaceCssUrls(node.textContent, replacements);
      }
    }
    const svg = document.createElementNS(SVGNS, "svg");
    svg.setAttribute("xmlns", SVGNS);
    svg.setAttribute("width", String(width));
    svg.setAttribute("height", String(height));
    svg.setAttribute("viewBox", `0 0 ${width} ${height}`);
    const foreignObject = document.createElementNS(SVGNS, "foreignObject");
    foreignObject.setAttribute("x", "0");
    foreignObject.setAttribute("y", "0");
    foreignObject.setAttribute("width", String(width));
    foreignObject.setAttribute("height", String(height));
    foreignObject.append(wrap);
    svg.append(foreignObject);
    const ser = new XMLSerializer();
    const img = new Image(width, height);
    img.src = `data:image/svg+xml;charset=utf-8,${encodeURIComponent(ser.serializeToString(svg))}`;
    await img.decode().catch(
      () =>
        new Promise((ok, no) => {
          const failed = () => no(new Error("the slide picture did not load"));
          if (img.complete) return img.naturalWidth ? ok(null) : failed();
          img.onload = ok;
          img.onerror = failed;
        })
    );
    if (ctx.raster || ctx.urls.size) await settle(img, width, height);
    return img;
  }

  // WebKit loads the images nested in an SVG picture (canvases, <img> and CSS images) only when the picture is drawn
  // at full size, and leaves them out of that draw: draw it until two frames in a row match (compared at 1/8 size)
  /** @param {HTMLImageElement} img @param {number} width @param {number} height */
  async function settle(img, width, height) {
    const c = document.createElement("canvas"),
      s = document.createElement("canvas");
    c.width = width;
    c.height = height;
    s.width = Math.ceil(width / 8);
    s.height = Math.ceil(height / 8);
    try {
      const g = c.getContext("2d"),
        sg = s.getContext("2d", { willReadFrequently: true });
      if (!g || !sg) throw new Error("this browser has no canvas memory left to settle the slide picture");
      const sum = () => {
        g.clearRect(0, 0, width, height);
        g.drawImage(img, 0, 0, width, height);
        sg.clearRect(0, 0, s.width, s.height);
        sg.drawImage(c, 0, 0, s.width, s.height);
        let h = 0;
        for (const v of new Uint32Array(sg.getImageData(0, 0, s.width, s.height).data.buffer)) h = (Math.imul(h, 31) + v) | 0;
        return h;
      };
      let prev = sum();
      for (let k = 0, same = 0; k < 30 && same < 2; k++) {
        await new Promise(ok => setTimeout(ok, 30));
        const h = sum();
        same = h === prev ? same + 1 : 0;
        prev = h;
      }
    } finally {
      c.width = c.height = s.width = s.height = 0; // WebKit frees a canvas's memory lazily unless it is emptied
    }
  }

  /** @param {HTMLCanvasElement} canvas @returns {Promise<Uint8Array>} */
  const jpeg = (canvas, quality = 0.9) =>
    new Promise((ok, no) => {
      try {
        canvas.toBlob(b => (b ? b.arrayBuffer().then(a => ok(new Uint8Array(a)), no) : no(new Error("JPEG encoding failed"))), "image/jpeg", quality);
      } catch (e) {
        no(e); // a tainted canvas: this browser keeps foreignObject pictures from being read back
      }
    });

  // PDF text strings as UTF-16BE hex with a byte-order mark: any title, no escaping
  const pdfText = s => {
    let hex = "<FEFF";
    for (let i = 0; i < s.length; i++) hex += s.charCodeAt(i).toString(16).padStart(4, "0").toUpperCase();
    return `${hex}>`;
  };
  const pdfDate = (d = new Date()) => `(D:${d.toISOString().replace(/[-:T]/g, "").slice(0, 14)}Z)`;
  /**
   * One PDF from JPEG pages: each page shows its image edge to edge (16:9 pages are 960 x 540 pt, the 13.33 x 7.5 in
   * widescreen slide size) and gets an outline entry with its title.
   * @param {{ jpeg: Uint8Array, width: number, height: number, title?: string }[]} pages
   * @param {{ title?: string }} [meta]
   * @returns {Blob}
   */
  function build(pages, meta = {}) {
    const enc = new TextEncoder(),
      parts = [],
      offs = [];
    let len = 0;
    const put = x => {
      const b = typeof x === "string" ? enc.encode(x) : x;
      parts.push(b);
      len += b.length;
    };
    const obj = (id, dict, stream) => {
      offs[id] = len;
      put(`${id} 0 obj\n${dict}\n`);
      if (stream) {
        put("stream\n");
        put(stream);
        put("\nendstream\n");
      }
      put("endobj\n");
    };
    put("%PDF-1.4\n");
    put(new Uint8Array([37, 0xe2, 0xe3, 0xcf, 0xd3, 10])); // binary marker: TextEncoder would widen high bytes
    const n = pages.length,
      P = i => 5 + i * 4; // page i: page, contents, image, outline item
    obj(1, `<< /Type /Catalog /Pages 2 0 R${n ? " /Outlines 4 0 R /PageMode /UseOutlines" : ""} >>`);
    obj(2, `<< /Type /Pages /Kids [${pages.map((_, i) => `${P(i)} 0 R`).join(" ")}] /Count ${n} >>`);
    obj(3, `<< /Title ${pdfText(meta.title || "")} /Producer ${pdfText("Cracktro")} /CreationDate ${pdfDate()} >>`);
    obj(4, n ? `<< /Type /Outlines /First ${P(0) + 3} 0 R /Last ${P(n - 1) + 3} 0 R /Count ${n} >>` : "<< /Type /Outlines /Count 0 >>");
    pages.forEach((p, i) => {
      const id = P(i),
        pw = 960,
        ph = +((960 * p.height) / p.width).toFixed(2),
        draw = enc.encode(`q ${pw} 0 0 ${ph} 0 0 cm /Im0 Do Q`);
      obj(id, `<< /Type /Page /Parent 2 0 R /MediaBox [0 0 ${pw} ${ph}] /Resources << /XObject << /Im0 ${id + 2} 0 R >> >> /Contents ${id + 1} 0 R >>`);
      obj(id + 1, `<< /Length ${draw.length} >>`, draw);
      obj(id + 2, `<< /Type /XObject /Subtype /Image /Width ${p.width} /Height ${p.height} /ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /DCTDecode /Length ${p.jpeg.length} >>`, p.jpeg);
      obj(id + 3, `<< /Title ${pdfText(p.title || `Slide ${i + 1}`)} /Parent 4 0 R${i ? ` /Prev ${P(i - 1) + 3} 0 R` : ""}${i < n - 1 ? ` /Next ${P(i + 1) + 3} 0 R` : ""} /Dest [${id} 0 R /Fit] >>`);
    });
    const size = 5 + n * 4,
      xref = len;
    let table = `xref\n0 ${size}\n0000000000 65535 f \n`;
    for (let i = 1; i < size; i++) table += `${String(offs[i]).padStart(10, "0")} 00000 n \n`;
    put(`${table}trailer\n<< /Size ${size} /Root 1 0 R /Info 3 0 R >>\nstartxref\n${xref}\n%%EOF\n`);
    return new Blob(parts, { type: "application/pdf" });
  }

  window.CracktroPdf = { picture, jpeg, build };
})();
