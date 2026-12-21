// Cracktro debug: a dependency-free, namespaced diagnostic logger for the browser and Node.
// Classic script (works from file://) that defines globalThis.CracktroDebug, and a CommonJS module in Node;
// Node ESM code imports it through ../debug.mjs. API, modeled on the `debug` package:
//   const log = CracktroDebug("cracktro:nav");  log("go %d", n);  log(() => expensive());  if (log.enabled) ...
// Namespaces are enabled by comma- or space-separated patterns: `*` wildcards and `-` exclusions
// ("cracktro:*,-cracktro:audio"). Sources: Node DEBUG or CRACKTRO_DEBUG; browser ?debug=, localStorage "debug",
// or globalThis.DEBUG. Disabled loggers only test a boolean, so leaving calls in hot paths costs almost nothing.
(root => {
  if (root.CracktroDebug) {
    if (typeof module === "object" && module?.exports) module.exports = root.CracktroDebug;
    return;
  }
  const isNode = typeof process === "object" && !!process?.versions?.node;
  /** @type {RegExp[]} */
  let names = [];
  /** @type {RegExp[]} */
  let skips = [];
  let current = "";
  /** @type {any[]} */
  const loggers = [];
  const toRegExp = (/** @type {string} */ p) => new RegExp(`^${p.replace(/[.+?^${}()|[\]\\]/g, "\\$&").replace(/\*/g, ".*?")}$`);
  const enabled = (/** @type {string} */ ns) => !skips.some(r => r.test(ns)) && names.some(r => r.test(ns));
  const enable = (/** @type {string | null | undefined} */ patterns) => {
    current = String(patterns ?? "").trim();
    names = [];
    skips = [];
    for (const p of current.split(/[\s,]+/).filter(Boolean)) (p[0] === "-" ? skips : names).push(toRegExp(p.replace(/^-/, "")));
    for (const log of loggers) log.enabled = enabled(log.namespace);
  };
  const disable = () => {
    const was = current;
    enable("");
    return was;
  };
  const read = () => {
    try {
      if (isNode) return process.env.CRACKTRO_DEBUG || process.env.DEBUG || "";
      const q = new URLSearchParams(root.location?.search ?? "").get("debug");
      if (q != null) return q || "cracktro:*";
      return root.localStorage?.getItem("debug") || root.DEBUG || "";
    } catch {
      return "";
    }
  };
  const COLORS = ["#0969da", "#1a7f37", "#9a6700", "#bc4c00", "#cf222e", "#8250df", "#bf3989", "#1b7c83"];
  const colorOf = (/** @type {string} */ ns) => {
    let h = 0;
    for (const c of ns) h = (h * 31 + c.charCodeAt(0)) | 0;
    return Math.abs(h) % COLORS.length;
  };
  const now = () => (typeof performance === "object" && performance?.now ? performance.now() : Date.now());
  // Prepends the namespace to a format string so console %s/%d/%o substitutions keep working.
  const format = (/** @type {string} */ ns, /** @type {number} */ color, /** @type {number} */ ms, /** @type {any[]} */ args) => {
    const head = typeof args[0] === "string" ? args.shift() : "";
    const tail = `+${Math.round(ms)}ms`;
    if (isNode) return [`${ns} ${head}`.trimEnd(), ...args, tail];
    return [`%c${ns}%c ${head}`.trimEnd(), `color:${COLORS[color]};font-weight:bold`, "", ...args, tail];
  };
  /** @param {...any} args */
  const write = (...args) => (isNode ? console.error : console.debug)(...args);
  /** @param {string} namespace */
  const createDebug = namespace => {
    const color = colorOf(namespace);
    let prev = 0;
    /** @param {...any} args */
    const log = (...args) => {
      if (!log.enabled) return;
      if (args.length === 1 && typeof args[0] === "function") args = [].concat(args[0]());
      const t = now();
      const ms = prev ? t - prev : 0;
      prev = t;
      createDebug.log(...format(namespace, color, ms, args));
    };
    log.namespace = namespace;
    log.enabled = enabled(namespace);
    log.extend = (/** @type {string} */ sub, sep = ":") => createDebug(`${namespace}${sep}${sub}`);
    loggers.push(log);
    return log;
  };
  createDebug.enable = enable;
  createDebug.disable = disable;
  createDebug.enabled = enabled;
  // The output sink; replace it to capture messages (tests) or route them elsewhere.
  createDebug.log = write;
  enable(read());
  root.CracktroDebug = createDebug;
  if (typeof module === "object" && module?.exports) module.exports = createDebug;
})(/** @type {any} */ (globalThis));
