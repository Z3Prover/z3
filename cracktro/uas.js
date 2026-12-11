/* Cracktro UAS: a native reader, indexer and replay model for Unified Agent Session (UAS) JSONL recordings.
 *
 * Written directly against the gh-aw UAS specification (v2.19.2) and its TypeScript schema; it does not depend on any
 * gh-aw runtime, CLI or UAS library. Layers, each usable on its own:
 *   parse()    JSONL text (or records) -> normalized events + diagnostics. Tolerates schema evolution, unknown types,
 *              mixed timestamp encodings, malformed lines and truncated tails; it never throws on bad input.
 *   build()    one or more parsed recordings -> an indexed Trace: sessions (runs, phases, agents, subagents) with only
 *              recorded parent/child evidence, inference calls, tools, MCP, network, security, safe outputs, retries,
 *              routing, context series, character footprints, models, phases and a capability matrix.
 *   query()    declarative filter/group/bin/limit over any Trace collection with a bounded cache; semantic zoom returns
 *              aggregated bins (flagged `aggregated`) plus the most significant individual items.
 *   stateAt()  the execution state at a logical time (binary search + prefix sums, no replay of history).
 *   inspect()  one event or record with its linked records (call <-> tool <-> session <-> context point).
 *   simDef()   the replay model for the Cracktro micro-simulator (discrete-event; logical time = recording seconds).
 * Every measurement carries its provenance: values are `recorded`, `derived` (computed only from recorded values),
 * `estimate` or `unavailable`; bytes, characters and tokens are never mixed. Nothing here invents a causal edge.
 *
 * Browser: window.CracktroUAS (classic script). Inside a simulator worker it registers its replay model on load.
 * Node: require()/import for tests and tools. Types: CracktroDeck.UAS in runtime.d.ts. Guide: uas-explorer.md.
 */
(function (root, factory) {
  const api = factory(root);
  if (typeof module === "object" && module.exports) module.exports = api;
  else root.CracktroUAS = api;
  api.autoRegister(root);
})(typeof globalThis !== "undefined" ? globalThis : this, function (root) {
  "use strict";

  const SPEC_VERSION = "2.19.2";
  // Where this script was loaded from (window side), used as the default replay model URL.
  const SELF_URL = (() => { try { return root.document?.currentScript?.src || ""; } catch { return ""; } })();
  const FORMAT_VERSION = 1;
  // The UAS event map (unified_session.d.ts UnifiedSessionEventMap). Other types are native passthrough records.
  const EVENT_MAP = new Set(("agent.execution agy.checkpoint assistant.message assistant.message_update assistant.reasoning " +
    "assistant.refusal context.coverage context.inference detection.result durable.restore durable.session engine.retry " +
    "eval.result execution.result experiment.assignment experiment.state firewall.event firewall.http_access " +
    "firewall.model_routing firewall.routing_learning firewall.steering firewall.token_usage firewall.upstream_error " +
    "github_api.rate_limit grader.manifest grader.result guardrail.admission guardrail.daily_aic harness.attempt " +
    "harness.decision harness.retry history.retrieval lifecycle.adoption mcp.configuration mcp.difc.filtered mcp.event " +
    "mcp.guard.blocked mcp.inventory mcp.rpc.request mcp.rpc.response mcp.tool_call memory.push model.baseline_estimate " +
    "model.config model.inventory model.resolution model_endpoint.mismatch model_routing.outcome routing.observation " +
    "plugin.installation prompt.system prompt.user runtime.container safe_output.error safe_output.execution " +
    "safe_output.request safe_output.result sdiff.coverage sdiff.group sdiff.observation session.checkpoint " +
    "session.collection session.collection_warning session.compaction_end session.compaction_start session.error " +
    "session.format session.info session.init session.result session.shutdown session.start session.task_complete " +
    "skill.conflict skill.context_delivered_ref skill.inventory skill.invoked tool.execution_complete tool.execution_start " +
    "tool.execution_update usage.report user.message workflow.info workflow.job_result").split(" "));
  // Engine-native passthrough types (Copilot CLI session events) that the explorer interprets. They are outside the UAS
  // event map, so they are reported separately from genuinely unknown types.
  const NATIVE_TYPES = new Set(["subagent.started", "subagent.completed", "subagent.failed", "subagent.selected", "session.tool_baseline",
    "session.model_change", "session.mode_changed", "session.usage_info", "tool.user_requested", "assistant.turn_start", "assistant.turn_end", "assistant.usage"]);

  // Categories drive filtering and the non-color encoding: every category has a distinct glyph.
  const CATEGORIES = [
    { id: "delegation", label: "Delegation", glyph: "⑂" },
    { id: "inference", label: "Inference", glyph: "◆" },
    { id: "routing", label: "Model routing", glyph: "⇄" },
    { id: "context", label: "Context", glyph: "▤" },
    { id: "tool", label: "Tools", glyph: "⚒" },
    { id: "mcp", label: "MCP", glyph: "⧉" },
    { id: "network", label: "Network", glyph: "⌁" },
    { id: "security", label: "Security", glyph: "⛨" },
    { id: "safe-output", label: "Safe outputs", glyph: "✉" },
    { id: "reliability", label: "Errors & retries", glyph: "↻" },
    { id: "audit", label: "Provenance & audit", glyph: "§" },
    { id: "turn", label: "Turns & messages", glyph: "❝" },
    { id: "session", label: "Session lifecycle", glyph: "●" },
    { id: "telemetry", label: "Other telemetry", glyph: "·" },
    { id: "other", label: "Unclassified", glyph: "?" },
  ];
  const RULES = [
    [/^subagent\./, "delegation"],
    [/^(context\.inference|firewall\.token_usage|session\.usage_record|usage\.report)$/, "inference"],
    [/^(model\.|model_routing\.|model_endpoint\.|routing\.|firewall\.model_routing|firewall\.routing_learning|session\.model_change)/, "routing"],
    [/^(mcp\.guard\.|mcp\.difc\.|detection\.|guardrail\.|firewall\.steering)/, "security"],
    [/compaction|^(context\.|prompt\.|history\.retrieval|session\.tool_baseline|session\.usage_checkpoint|session\.context_changed|instruction\.update|skill\.context_delivered_ref|memory\.)/, "context"],
    [/^mcp\./, "mcp"],
    [/^tool\./, "tool"],
    [/^firewall\.(http_access|upstream_error|event)$/, "network"],
    [/^safe_output\./, "safe-output"],
    [/^(harness\.|engine\.retry|agent\.execution|execution\.result|assistant\.refusal)|\.error$/, "reliability"],
    [/^(session\.(checkpoint|format|collection)|workflow\.|durable\.|runtime\.container|grader\.|eval\.|lifecycle\.)/, "audit"],
    [/^(assistant\.|user\.message|system\.)/, "turn"],
    [/^session\./, "session"],
    [/^(experiment\.|github_api\.|otel\.|skill\.|plugin\.|sdiff\.|agy\.)/, "telemetry"],
  ];
  const catCache = new Map();
  /** @param {string} type */
  function categorize(type) {
    let c = catCache.get(type);
    if (!c) {
      c = (RULES.find(([re]) => re.test(type)) || [null, "other"])[1];
      if (catCache.size < 4096) catCache.set(type, c);
    }
    return c;
  }

  // ---------- small helpers ----------
  const isObj = v => !!v && typeof v === "object" && !Array.isArray(v);
  const num = v => (typeof v === "number" && Number.isFinite(v) ? v : typeof v === "string" && v.trim() !== "" && Number.isFinite(+v) ? +v : null);
  const str = v => (typeof v === "string" && v ? v : null);
  const first = (...vs) => { for (const v of vs) if (v != null && v !== "") return v; return null; };
  const sum = (a, f) => a.reduce((s, x) => s + (f(x) || 0), 0);
  /** Number of sorted values <= x. */
  function upper(arr, x) {
    let lo = 0, hi = arr.length;
    while (lo < hi) { const m = (lo + hi) >> 1; if (arr[m] <= x) lo = m + 1; else hi = m; }
    return lo;
  }
  /** Timestamps arrive as ISO strings, epoch s/ms/µs/ns numbers or numeric strings; normalized to epoch ms by magnitude. */
  function toMs(v) {
    if (v == null || v === "") return null;
    if (typeof v === "string" && !/^\s*-?\d+(\.\d+)?\s*$/.test(v)) { const p = Date.parse(v); return Number.isFinite(p) ? p : null; }
    const n = typeof v === "string" ? Number(v) : v;
    if (typeof n !== "number" || !Number.isFinite(n) || n <= 0) return null;
    return n > 1e17 ? n / 1e6 : n > 1e14 ? n / 1e3 : n > 1e11 ? n : n * 1e3;
  }
  function utf8Bytes(s) {
    let b = 0;
    for (let i = 0; i < s.length; i++) {
      const c = s.charCodeAt(i);
      b += c < 0x80 ? 1 : c < 0x800 ? 2 : c >= 0xd800 && c <= 0xdbff ? (i++, 4) : 3;
    }
    return b;
  }
  /** Size of a payload field: from the publication `_redacted` measurement, or measured when the text is present. */
  function size(d, key) {
    if (!isObj(d)) return null;
    const r = isObj(d._redacted) && isObj(d._redacted[key]) ? d._redacted[key] : null;
    if (r && (num(r.chars) != null || num(r.bytes) != null)) return { chars: num(r.chars), bytes: num(r.bytes), source: "measured before redaction" };
    const v = d[key];
    if (v == null) return null;
    const s = typeof v === "string" ? v : JSON.stringify(v);
    return { chars: s.length, bytes: utf8Bytes(s), source: "measured" };
  }
  /** Normalizes a usage object (ContextInferenceData.usage, firewall usage, agentMetrics usage). Tokens only. */
  function usage(u) {
    if (!isObj(u)) return null;
    const input = num(first(u.inputTokens, u.input_tokens, u.promptTokens, u.prompt_tokens));
    const output = num(first(u.outputTokens, u.output_tokens, u.completionTokens, u.completion_tokens));
    if (input == null && output == null) return null;
    const cacheRead = num(first(u.cacheReadInputTokens, u.cacheReadTokens, u.cache_read_input_tokens)) || 0;
    const cacheWrite = num(first(u.cacheCreationInputTokens, u.cacheWriteTokens, u.cache_creation_input_tokens)) || 0;
    const reasoning = num(first(u.reasoningTokens, u.reasoning_tokens));
    // inputTokensIncludeCache tells whether inputTokens already counts cache reads and writes; never add them twice.
    const includes = u.inputTokensIncludeCache === true;
    const prompt = (input || 0) + (includes ? 0 : cacheRead + cacheWrite);
    return { input: input || 0, output: output || 0, cacheRead, cacheWrite, reasoning, prompt, uncached: Math.max(0, prompt - cacheRead) };
  }
  const cost = (value, kind, source, extra) => ({ value, unit: "AIC", kind, source, ...extra });

  // ---------- parse ----------
  /**
   * Parses UAS JSONL (string) or an array of records/lines into normalized events. Never throws on bad input.
   * @param {string | any[]} input @param {{ rec?: number, name?: string, meta?: any }} [opts]
   */
  function parse(input, opts = {}) {
    const rec = opts.rec || 0;
    const diag = {
      lines: 0, events: 0, blank: 0, malformed: 0, malformedSample: [], truncatedTail: false,
      unknownTypes: {}, nativeTypes: {}, formatVersion: null, warnings: [], untimed: 0, anchored: 0, outliers: 0, noClock: false,
    };
    const bad = (line, reason) => { diag.malformed++; if (diag.malformedSample.length < 8) diag.malformedSample.push({ line, reason }); };
    let items;
    let endsWithNewline = true;
    if (typeof input === "string") {
      endsWithNewline = /\n\s*$/.test(input) || input.trim() === "";
      items = input.split("\n");
      if (items.length && items[items.length - 1].trim() === "") items.pop();
    } else items = Array.isArray(input) ? input : [];
    const events = [];
    items.forEach((raw, n) => {
      diag.lines++;
      let e = raw;
      if (typeof raw === "string") {
        if (!raw.trim()) { diag.blank++; return; }
        try { e = JSON.parse(raw); } catch (err) {
          if (n === items.length - 1 && !endsWithNewline) diag.truncatedTail = true;
          else bad(n + 1, "invalid JSON");
          return;
        }
      }
      if (!isObj(e)) return bad(n + 1, "not an object");
      if (typeof e.type !== "string" || !e.type) return bad(n + 1, "missing type");
      const data = isObj(e.data) ? e.data : {};
      const prov = isObj(e.provenance) ? e.provenance : {};
      const known = EVENT_MAP.has(e.type) ? "uas" : NATIVE_TYPES.has(e.type) ? "native" : false;
      if (!known) diag.unknownTypes[e.type] = (diag.unknownTypes[e.type] || 0) + 1;
      else if (known === "native") diag.nativeTypes[e.type] = (diag.nativeTypes[e.type] || 0) + 1;
      if (e.type === "session.format") {
        diag.formatVersion = num(data.version);
        if (diag.formatVersion != null && diag.formatVersion > FORMAT_VERSION)
          diag.warnings.push(`format version ${diag.formatVersion} is newer than ${FORMAT_VERSION}; unknown fields are ignored`);
      }
      const ts = toMs(e.timestamp) ?? toMs(prov.timestampMs) ?? toMs(data.timestamp);
      events.push({
        rec, seq: events.length, line: n + 1, type: e.type, cat: categorize(e.type), known,
        ts, anchored: ts == null ? "untimed" : null, outlier: false,
        agent: str(e.agentId) || str(data.agentId), phase: str(prov.phase), component: str(prov.component),
        attempt: str(prov.attemptId), id: str(e.id), parentId: str(e.parentId), data,
      });
    });
    diag.events = events.length;
    anchor(events, diag);
    let start = Infinity, end = -Infinity;
    for (const e of events) { if (e.ts < start) start = e.ts; if (e.ts > end) end = e.ts; }
    return { rec, name: opts.name || null, meta: opts.meta || null, events, diagnostics: diag, start: events.length ? start : 0, end: events.length ? end : 0 };
  }

  /** Gives untimed events a position: their phase's first timed instant, else the previous timed event (flagged). */
  function anchor(events, diag) {
    const timed = events.filter(e => e.ts != null);
    diag.untimed = events.length - timed.length;
    if (!timed.length) {
      diag.noClock = events.length > 0;
      events.forEach((e, k) => { e.ts = k; e.anchored = "order"; });
      return;
    }
    // Outliers: timestamps far outside the bulk of the recording (e.g. a 1970 epoch default) are clamped and flagged.
    // The interquartile range is robust even when a short recording has a single wild timestamp.
    const sorted = timed.map(e => e.ts).sort((a, b) => a - b);
    const q = p => sorted[Math.min(sorted.length - 1, Math.floor(p * (sorted.length - 1)))];
    const q1 = q(0.25), q3 = q(0.75), pad = Math.max(12 * 3600e3, (q3 - q1) * 20);
    const inside = sorted.filter(x => x >= q1 - pad && x <= q3 + pad);
    const lo = inside[0], hi = inside[inside.length - 1];
    for (const e of timed) {
      if (e.ts < q1 - pad || e.ts > q3 + pad) { e.ts = Math.min(hi, Math.max(lo, e.ts)); e.outlier = true; diag.outliers++; }
    }
    const phaseStart = new Map();
    for (const e of timed) if (e.phase && !(phaseStart.get(e.phase) <= e.ts)) phaseStart.set(e.phase, e.ts);
    let prev = null;
    for (const e of events) {
      if (e.anchored == null) { prev = e.ts; continue; }
      const p = e.phase != null ? phaseStart.get(e.phase) : undefined;
      if (p != null) { e.ts = p; e.anchored = "phase start"; }
      else if (prev != null) { e.ts = prev; e.anchored = "previous event"; }
      else { e.ts = sorted[0]; e.anchored = "recording start"; }
      diag.anchored++;
    }
  }

  // ---------- build ----------
  /**
   * Indexes one or more related recordings into a Trace.
   * @param {any} recordings string | record[] | parsed | Array<{ text?, events?, name?, meta? } | parsed>
   * @param {{ align?: "absolute" | "start", names?: string[] }} [opts]
   */
  function build(recordings, opts = {}) {
    const list = Array.isArray(recordings) && recordings.length && (typeof recordings[0] !== "object" || recordings[0] === null || "type" in recordings[0])
      ? [recordings] : Array.isArray(recordings) ? recordings : [recordings];
    const recs = list.map((r, k) => {
      const p = r && r.diagnostics && r.events ? r
        : typeof r === "string" || Array.isArray(r) ? parse(r, { rec: k })
          : parse(r?.text ?? r?.events ?? "", { rec: k, name: r?.name, meta: r?.meta });
      p.rec = k;
      for (const e of p.events) e.rec = k;
      if (opts.names?.[k]) p.name = opts.names[k];
      return p;
    });
    const align = opts.align === "start" ? "start" : "absolute";
    const events = [];
    for (const p of recs) {
      const off = align === "start" ? p.start : 0;
      for (const e of p.events) { e.rel = e.ts - off; events.push(e); }
    }
    let t0 = Infinity;
    for (const e of events) if (e.rel < t0) t0 = e.rel;
    if (!Number.isFinite(t0)) t0 = 0;
    for (const e of events) e.t = e.rel - t0;
    events.sort((a, b) => a.t - b.t || a.rec - b.rec || a.seq - b.seq);
    events.forEach((e, i) => { e.i = i; });
    const T = {
      spec: SPEC_VERSION, formatVersion: FORMAT_VERSION, align, t0, epoch: align === "absolute" ? t0 : null,
      recordings: [], events, eventT: events.map(e => e.t), duration: events.length ? events[events.length - 1].t : 0,
      sessions: [], sessionIndex: new Map(), calls: [], tools: [], mcp: { servers: [], rpc: [], definitions: [] }, network: [], security: [],
      safeOutputs: [], retries: [], routing: [], transitions: [], context: { series: {}, compactions: [], resets: [], observations: [] },
      footprint: [], models: [], phases: [], notes: [], byEvent: new Map(), cost: null, capabilities: null, cache: new Map(),
    };
    T.id = `uas:${events.length}:${Math.round(T.duration)}:${recs.map(r => r.diagnostics.lines).join(",")}`;
    for (const p of recs) indexRecording(T, p);
    finish(T);
    return T;
  }

  function newSession(T, id, init) {
    let s = T.sessionIndex.get(id);
    if (!s) {
      s = {
        id, kind: "agent", label: id, rec: 0, parent: null, relation: null, evidence: null, depth: 0, children: [],
        model: null, models: [], definition: null, start: Infinity, end: -Infinity, lifetime: null, completed: null,
        events: 0, cats: {}, busy: [], recorded: {}, metrics: null, ...init,
      };
      T.sessionIndex.set(id, s);
      T.sessions.push(s);
    }
    return s;
  }

  function indexRecording(T, p) {
    const k = p.rec;
    const evs = T.events.filter(e => e.rec === k);
    const wf = evs.find(e => e.type === "workflow.info")?.data;
    const run = newSession(T, `r${k}`, {
      kind: "run", rec: k, relation: "recording", evidence: "recording",
      label: p.name || p.meta?.label || str(wf?.workflow) || str(p.meta?.workflow_name) || `Recording ${k + 1}`,
    });
    const meta = { ...(p.meta || {}) };
    if (wf) Object.assign(meta, { workflow: wf.workflow ?? null, runId: wf.runId ?? null, engine: wf.engineId ?? null, model: wf.model ?? null, trigger: wf.triggerType ?? null });
    T.recordings.push({ rec: k, name: run.label, meta, diagnostics: p.diagnostics, start: p.start, end: p.end, events: evs.length });
    const servers = new Map();
    const windows = new Map();
    for (const e of evs) {
      const d = e.data;
      if (e.type === "mcp.configuration" && Array.isArray(d.servers))
        for (const s of d.servers) if (isObj(s) && str(s.serverName)) servers.set(s.serverName, { ...(servers.get(s.serverName) || {}), name: s.serverName, transport: s.transport ?? null });
      if (e.type === "mcp.inventory" && Array.isArray(d.servers))
        for (const s of d.servers) if (isObj(s) && str(s.name)) servers.set(s.name, {
          ...(servers.get(s.name) || {}), name: s.name, availability: s.availability ?? null, version: s.version ?? null,
          tools: Array.isArray(s.tools) ? s.tools.length : null, toolListComplete: s.toolListComplete ?? null,
        });
      if (e.type === "model.inventory" && Array.isArray(d.endpoints))
        for (const ep of d.endpoints) for (const m of ep?.routingModels || []) if (str(m?.modelId) && num(m.contextWindowTokens)) windows.set(m.modelId, num(m.contextWindowTokens));
    }
    const rs = { k, run, servers, windows, toolsById: new Map(), rpcQueues: new Map(), safe: new Map(), safeByUrl: new Map(), compactions: new Map(), fw: [] };
    const phaseOf = e => {
      if (!e.phase) return run;
      return newSession(T, `r${k}/${e.phase}`, { kind: "phase", rec: k, label: e.phase, parent: run.id, relation: "phase", evidence: "provenance.phase" });
    };
    const agentLike = e => e.component === "agent" || (!e.component && /^(assistant|user|system|tool|subagent|session|context|skill|instruction)\./.test(e.type));
    const main = () => {
      const s = T.sessionIndex.get(`r${k}/agent/main`);
      if (s) return s;
      const host = T.sessionIndex.get(`r${k}/agent`) || run;
      return newSession(T, `r${k}/agent/main`, { kind: "agent", rec: k, label: "main", parent: host.id, relation: host === run ? "recording" : "phase", evidence: host === run ? "recording" : "provenance.phase" });
    };
    for (const e of evs) {
      const phase = phaseOf(e);
      let s;
      if (e.agent && e.agent !== "main") {
        s = newSession(T, `r${k}/agent/${e.agent}`, { kind: "subagent", rec: k, label: e.agent.slice(0, 8), agentId: e.agent, phaseHost: phase.id });
      } else if (e.agent === "main" || agentLike(e)) s = main();
      else s = phase;
      e.session = s.id;
      s.events++;
      s.cats[e.cat] = (s.cats[e.cat] || 0) + 1;
      if (!e.anchored) { if (e.t < s.start) s.start = e.t; if (e.t > s.end) s.end = e.t; }
      if (phase !== run && !e.anchored) { if (e.t < phase.start) phase.start = e.t; if (e.t > phase.end) phase.end = e.t; }
      record(T, rs, e, s);
    }
    // Delegation edges only where recorded: subagent.started.toolCallId names the parent's tool call.
    for (const s of T.sessions) {
      if (s.rec !== k || s.kind !== "subagent" || s.parent) continue;
      const fork = s.forkCall && rs.toolsById.get(s.forkCall);
      if (fork && fork.session !== s.id) {
        s.parent = fork.session;
        s.relation = "delegation";
        s.evidence = { via: "subagent.started.toolCallId = tool.execution_start.toolCallId", fork: fork.i0, forkT: fork.t, join: fork.i1 ?? null, joinT: fork.i1 != null ? fork.t1 : null };
        fork.delegate = s.id;
      } else {
        s.parent = s.phaseHost || run.id;
        s.relation = "contained";
        s.evidence = "delegating call not recorded";
        T.notes.push(`${s.label}: delegating tool call not recorded; shown inside its phase without an invented parent`);
      }
    }
    // Firewall token records carry the recorded per-call AIC; match them to context.inference by usage and time.
    const byKey = new Map();
    for (const c of T.calls) if (c.rec === k && c.source === "context.inference") {
      const key = `${c.model}|${c.tokens.input}|${c.tokens.output}`;
      (byKey.get(key) || byKey.set(key, []).get(key)).push(c);
    }
    // The proxy logs one request in several files (token-usage + proxy-events); merge by requestId, keeping the richest record.
    const fwGroups = new Map(), fwList = [];
    for (const r of rs.fw) {
      const id = str(r.e.data.requestId);
      const g = id && fwGroups.get(id);
      if (!g) { const ng = { ...r, dups: [] }; fwList.push(ng); if (id) fwGroups.set(id, ng); continue; }
      if (!g.u && r.u) { g.dups.push(g.e); g.e = r.e; g.u = r.u; } else g.dups.push(r.e);
    }
    for (const { e, u, dups } of fwList) {
      const d = e.data;
      const alias = target => { for (const x of dups) T.byEvent.set(x.i, target); };
      const cands = (byKey.get(`${str(d.model)}|${u?.input}|${u?.output}`) || []).filter(c => c.fw == null && Math.abs(c.t - e.t) <= 30e3);
      cands.sort((a, b) => Math.abs(a.t - e.t) - Math.abs(b.t - e.t));
      const aic = num(d.aic);
      if (cands.length) {
        const c = cands[0];
        c.fw = e.i;
        if (aic != null) c.cost = cost(aic, "recorded", "firewall.token_usage.aic");
        if (c.latencyMs == null) c.latencyMs = num(d.durationMs);
        c.provider = c.provider || str(d.provider);
        T.byEvent.set(e.i, { kind: "call", index: c.index });
        alias({ kind: "call", index: c.index });
      } else {
        const c = addCall(T, e, T.sessionIndex.get(e.session), {
          source: "firewall.token_usage", model: str(d.model), provider: str(d.provider), tokens: u, latencyMs: num(d.durationMs),
          status: num(d.status) != null && num(d.status) >= 400 ? "failed" : "completed",
          cost: aic != null ? cost(aic, "recorded", "firewall.token_usage.aic") : cost(null, "unavailable", "no AIC recorded"),
        });
        alias({ kind: "call", index: c.index });
      }
    }
    T.mcp.servers.push(...[...servers.values()].map(s => ({ ...s, rec: k })));
    rs.windows.forEach((w, m) => { if (!T.windows) T.windows = new Map(); T.windows.set(m, w); });
  }

  function addCall(T, e, s, c) {
    const call = {
      index: T.calls.length, i: e.i, t: e.t, rec: e.rec, session: s.id, model: null, provider: null, purpose: "task", status: "completed",
      latencyMs: null, tokens: null, window: null, windowSource: null, conversation: null, fw: null, cost: cost(null, "unavailable", "no AIC recorded"), ...c,
    };
    call.t0 = call.latencyMs != null ? Math.max(0, call.t - call.latencyMs) : call.t;
    T.calls.push(call);
    T.byEvent.set(e.i, { kind: "call", index: call.index });
    if (call.latencyMs) s.busy.push([call.t0, call.t]);
    return call;
  }

  /** Per-event extraction into typed record collections. */
  function record(T, rs, e, s) {
    const d = e.data, k = rs.k;
    switch (e.type) {
      case "session.start":
        s.lifetime = { start: e.t, end: null }; s.model = str(d.model) || s.model; s.conversation = str(d.sessionId); break;
      case "session.shutdown":
        if (!s.lifetime) s.lifetime = { start: s.start, end: null };
        s.lifetime.end = e.t; s.completed = true;
        if (num(d.totalNanoAiu) != null) s.recorded.shutdownAic = cost(num(d.totalNanoAiu) / 1e9, "recorded", "session.shutdown.totalNanoAiu", { scope: "agent session incl. subagents" });
        break;
      case "session.result":
        if (isObj(d.agentMetrics)) for (const [name, m] of Object.entries(d.agentMetrics)) if (isObj(m))
          (rs.agentMetrics ||= new Map()).set(name, { aic: num(m.totalNanoAiu) != null ? num(m.totalNanoAiu) / 1e9 : null, invocations: num(m.invocationCount), apiMs: num(m.totalApiDurationMs) });
        break;
      case "subagent.started":
        Object.assign(s, {
          label: str(d.agentDisplayName) || str(d.agentName) || s.label, definition: str(d.agentName), model: str(d.model) || s.model,
          modelSource: str(d.modelSelectionSource), mode: str(d.executionMode), forkCall: str(d.toolCallId),
          lifetime: { start: e.t, end: null }, completed: false,
        });
        T.routing.push({ i: e.i, t: e.t, rec: k, session: s.id, kind: "subagent-model", from: null, to: str(d.model), source: str(d.modelSelectionSource), fallback: /fallback/i.test(d.modelSelectionSource || ""), evidence: e.type });
        break;
      case "subagent.completed":
        if (!s.lifetime) s.lifetime = { start: s.start, end: null };
        s.lifetime.end = e.t; s.completed = true;
        s.recorded.subagent = { durationMs: num(d.durationMs), totalTokens: num(d.totalTokens), totalToolCalls: num(d.totalToolCalls), firstModel: str(d.firstDispatchedModel), model: str(d.model) };
        break;
      case "subagent.failed":
        if (!s.lifetime) s.lifetime = { start: s.start, end: null };
        s.lifetime.end = e.t; s.completed = false; s.failed = true;
        T.retries.push({ i: e.i, t: e.t, rec: k, session: s.id, kind: "subagent-failure", label: `${s.label} failed` });
        break;
      case "context.inference": {
        const u = usage(d.usage);
        const model = str(d.model);
        const w = num(d.contextWindowTokens);
        const c = addCall(T, e, s, {
          source: "context.inference", model, provider: str(d.provider), purpose: str(d.purpose) || "task", status: str(d.status) || "completed",
          latencyMs: num(d.durationMs), tokens: u, conversation: str(d.conversationId), callId: str(d.callId),
          window: w ?? (model && rs.windows.get(model)) ?? null, windowSource: w != null ? "context.inference" : model && rs.windows.has(model) ? "model.inventory" : null,
        });
        if (c.status === "failed") T.retries.push({ i: e.i, t: e.t, rec: k, session: s.id, kind: "inference-failure", call: c.index, label: `Inference failed (${model || "model?"})` });
        break;
      }
      case "firewall.token_usage":
        rs.fw.push({ e, u: usage(d.usage) });
        break;
      case "usage.report": {
        const u = usage(isObj(d.usage) ? d.usage : d);
        if (u) addCall(T, e, s, { source: "usage.report", model: str(d.model), tokens: u, latencyMs: num(d.durationMs) });
        break;
      }
      case "tool.execution_start": {
        const id = str(d.toolCallId) || `${e.i}`;
        const name = str(d.toolName) || "tool";
        const server = str(d.mcpServerName) || [...rs.servers.keys()].find(n => name.startsWith(`${n}-`)) || null;
        const arg = size(d, "arguments") || size(d, "input") || size(d, "command");
        const tool = {
          index: T.tools.length, id, i0: e.i, i1: null, t: e.t, t1: null, rec: k, session: s.id, name, server,
          serverSource: d.mcpServerName ? "tool.execution_start.mcpServerName" : server ? "tool-name prefix of a configured server" : null,
          model: str(d.model), ok: null, args: arg, result: null, durationMs: null, open: true,
        };
        rs.toolsById.set(id, tool);
        T.tools.push(tool);
        T.byEvent.set(e.i, { kind: "tool", index: tool.index });
        break;
      }
      case "tool.execution_complete": {
        const id = str(d.toolCallId) || `${e.i}`;
        let tool = rs.toolsById.get(id);
        if (!tool) {
          tool = { index: T.tools.length, id, i0: null, i1: null, t: e.t, t1: null, rec: k, session: s.id, name: str(d.toolName) || "tool", server: str(d.mcpServerName), model: str(d.model), ok: null, args: null, result: null, durationMs: null, noStart: true };
          T.tools.push(tool);
          rs.toolsById.set(id, tool);
        }
        Object.assign(tool, { i1: e.i, t1: e.t, ok: d.success !== false, result: size(d, "result"), durationMs: e.t - tool.t, open: false, exitCode: num(d.exitCode) });
        T.byEvent.set(e.i, { kind: "tool", index: tool.index });
        T.sessionIndex.get(tool.session).busy.push([tool.t, tool.t1]);
        if (!tool.ok) T.retries.push({ i: e.i, t: e.t, rec: k, session: tool.session, kind: "tool-failure", tool: tool.index, label: `${tool.name} failed` });
        break;
      }
      case "mcp.rpc.request": {
        const server = str(d.serverName) || "?";
        const r = { index: T.mcp.rpc.length, i0: e.i, i1: null, t: e.t, t1: null, rec: k, session: s.id, server, method: str(d.method), tool: str(d.toolName), rpcId: d.rpcId ?? null, error: null, latencyMs: null, args: size(d, "params") || size(d, "arguments") };
        T.mcp.rpc.push(r);
        (rs.rpcQueues.get(server) || rs.rpcQueues.set(server, []).get(server)).push(r);
        T.byEvent.set(e.i, { kind: "rpc", index: r.index });
        break;
      }
      case "mcp.rpc.response": {
        const q = rs.rpcQueues.get(str(d.serverName) || "?") || [];
        const at = d.rpcId != null ? q.findIndex(r => r.rpcId == null || r.rpcId === d.rpcId) : 0;
        const r = at >= 0 ? q.splice(at, 1)[0] : null;
        if (r) {
          Object.assign(r, { i1: e.i, t1: e.t, latencyMs: e.t - r.t, error: d.error != null || isObj(d._redacted) && "error" in d._redacted, result: size(d, "result") });
          T.byEvent.set(e.i, { kind: "rpc", index: r.index });
          if (r.error) T.retries.push({ i: e.i, t: e.t, rec: k, session: r.session, kind: "mcp-error", label: `${r.server}${r.method ? ` ${r.method}` : ""} error` });
        }
        break;
      }
      case "session.tool_baseline": case "mcp.inventory":
        if (Array.isArray(d.tools)) T.mcp.definitions.push({ i: e.i, t: e.t, rec: k, session: s.id, surface: str(d.surface), tools: d.tools.length, deferred: d.tools.filter(x => x?.deferred).length, size: null });
        break;
      case "firewall.http_access": {
        const decision = str(d.decision) || "?";
        const verdict = /DENIED/i.test(decision) ? "blocked" : /TUNNEL|MISS|HIT|ALLOW/i.test(decision) ? "allowed" : "unclassified";
        const n = { index: T.network.length, i: e.i, t: e.t, rec: k, session: s.id, host: str(d.host) || "?", method: str(d.method), status: num(d.status), decision, verdict };
        T.network.push(n);
        T.byEvent.set(e.i, { kind: "network", index: n.index });
        if (verdict === "blocked") security(T, e, s, "network-block", "blocked", `Blocked ${n.host}`, { host: n.host });
        break;
      }
      case "firewall.upstream_error":
        T.retries.push({ i: e.i, t: e.t, rec: k, session: s.id, kind: "upstream-error", label: `Upstream error${num(d.status) ? ` ${num(d.status)}` : ""}` });
        break;
      case "firewall.steering":
        security(T, e, s, "steering", "intervention", `Steering: ${str(d.trigger) || str(d.event) || "?"}`, {}); break;
      case "mcp.guard.blocked": case "mcp.difc.filtered": {
        const blocked = e.type === "mcp.guard.blocked";
        const linked = str(d.toolCallId) && rs.toolsById.get(d.toolCallId);
        security(T, e, s, blocked ? "mcp-block" : "difc-filter", blocked ? "blocked" : "intervention",
          `${blocked ? "Guard blocked" : "DIFC filtered"} ${str(d.toolName) || str(d.method) || str(d.serverName) || "MCP call"}`,
          { server: str(d.serverName), tool: linked ? linked.index : null, cause: linked ? "toolCallId (recorded)" : null, sizes: { input: d.inputSize ?? null, output: d.outputSize ?? null, unit: "unspecified by the spec" } });
        break;
      }
      case "detection.result": {
        const flags = ["maliciousPatch", "promptInjection", "secretLeak"].filter(f => d[f] === true);
        security(T, e, s, "threat-detection", flags.length ? "threat" : "check", flags.length ? `Threat detected: ${flags.join(", ")}` : `Threat detection: ${str(d.conclusion) || "no threats"}`, { flags });
        break;
      }
      case "model_endpoint.mismatch":
        security(T, e, s, "routing-policy", "intervention", "Model endpoint mismatch", {}); break;
      case "safe_output.error":
        security(T, e, s, "safe-output", "intervention", `Safe output error${str(d.type) ? ` (${d.type})` : ""}`, {}); break;
      case "model.config":
        T.routing.push({ i: e.i, t: e.t, rec: k, session: s.id, kind: "policy", from: null, to: str(d.baselineModel), source: d.routing?.enabled ? "routing enabled" : "routing disabled", fallback: false, evidence: e.type, blocked: d.models?.blocked?.length || 0 });
        if (d.models?.blocked?.length) security(T, e, s, "routing-policy", "check", `Model policy blocks ${d.models.blocked.length} model(s)`, {});
        break;
      case "model.resolution":
        T.routing.push({ i: e.i, t: e.t, rec: k, session: s.id, kind: "resolution", role: str(d.role), from: str(d.configured_model), to: str(d.resolved_model), source: str(d.selection_source), fallback: /fallback/i.test(d.selection_source || ""), evidence: e.type });
        break;
      case "firewall.model_routing": case "model_routing.outcome": case "routing.observation": {
        const to = str(first(d.selectedModel, d.selected_model, d.wireModel, d.model));
        const dev = Array.isArray(d.deviations) ? d.deviations.length : 0;
        const unavailable = Array.isArray(d.unavailable) ? d.unavailable.length : 0;
        T.routing.push({
          i: e.i, t: e.t, rec: k, session: s.id, kind: e.type === "model_routing.outcome" ? "outcome" : "route", from: str(first(d.requestedModel, d.requested_model)), to,
          source: str(first(d.outcome, d.phase, d.status)), effort: str(first(d.selectedEffort, d.appliedEffort, d.effort)), latencyMs: num(d.latencyMs),
          fallback: dev > 0 || unavailable > 0 || /fallback|fail/i.test(String(first(d.outcome, d.status, d.failureCode) || "")), deviations: dev, unavailable, evidence: e.type,
        });
        break;
      }
      case "session.model_change":
        T.routing.push({ i: e.i, t: e.t, rec: k, session: s.id, kind: "model-change", from: str(d.previousModel), to: str(d.newModel), source: str(d.source), fallback: false, evidence: e.type });
        if (str(d.newModel)) s.model = s.model || d.newModel;
        break;
      case "session.compaction_start": case "session.compaction_end": {
        const id = str(d.compactionId) || `${s.id}:${rs.compactions.size}`;
        const c = rs.compactions.get(id) || { id, rec: k, session: s.id, t: e.t, t1: null, i0: e.i, i1: null, pre: null, post: null, summary: null, strategy: null, trigger: null, status: null };
        if (e.type === "session.compaction_start") Object.assign(c, { t: e.t, i0: e.i, pre: num(d.preContextTokens), strategy: str(d.strategy), trigger: str(d.trigger), from: str(d.beforeSegmentId) });
        else Object.assign(c, { t1: e.t, i1: e.i, post: num(d.postContextTokens), summary: num(d.summaryTokens), status: str(d.status), pre: c.pre ?? num(d.preContextTokens) });
        if (!rs.compactions.has(id)) { rs.compactions.set(id, c); T.context.compactions.push(c); }
        T.byEvent.set(e.i, { kind: "compaction", index: T.context.compactions.indexOf(c) });
        break;
      }
      case "safe_output.request": case "safe_output.execution": case "safe_output.result": {
        const id = str(d.output_id) || str(d.outputId);
        const url = str(d.url);
        let so = (id && rs.safe.get(id)) || (url && rs.safeByUrl.get(url));
        if (!so) {
          so = { index: T.safeOutputs.length, rec: k, session: s.id, id, type: str(d.type), t: e.t, request: null, execution: null, result: null, status: null, staged: null };
          T.safeOutputs.push(so);
        }
        if (id) rs.safe.set(id, so);
        if (url) rs.safeByUrl.set(url, so);
        const stage = e.type.slice("safe_output.".length);
        so[stage] = { i: e.i, t: e.t, status: str(d.status) };
        so.type = so.type || str(d.type);
        so.status = str(d.status) || so.status;
        if (d.staged != null) so.staged = !!d.staged;
        so.t = Math.min(so.t, e.t);
        T.byEvent.set(e.i, { kind: "safeOutput", index: so.index });
        break;
      }
      case "engine.retry":
        T.retries.push({ i: e.i, t: e.t, rec: k, session: s.id, kind: "engine-retry", attempt: num(d.attempt), maxRetries: num(d.maxRetries), backoffMs: num(d.backoffMs), label: `Engine retry ${num(d.attempt) ?? "?"}${num(d.maxRetries) ? `/${num(d.maxRetries)}` : ""}` });
        break;
      case "harness.retry": {
        const results = Array.isArray(d.attemptResults) ? d.attemptResults : [];
        if ((num(d.attempts) || results.length) > 1 || results.some(r => r?.outcome && r.outcome !== "success"))
          T.retries.push({ i: e.i, t: e.t, rec: k, session: s.id, kind: "harness-retry", attempts: num(d.attempts) || results.length, outcomes: results.map(r => r?.outcome ?? null), label: `Harness: ${num(d.attempts) || results.length} attempt(s)` });
        break;
      }
      case "harness.attempt":
        if (d.outcome && d.outcome !== "success") T.retries.push({ i: e.i, t: e.t, rec: k, session: s.id, kind: "attempt-failure", attempt: num(d.attempt), outcome: d.outcome, failureClasses: d.failureClasses || [], label: `Attempt ${num(d.attempt) ?? "?"}: ${d.outcome}` });
        break;
      case "session.error":
        T.retries.push({ i: e.i, t: e.t, rec: k, session: s.id, kind: "error", code: first(d.code, d.statusCode, d.errorType), label: `Error${first(d.errorType, d.code, d.statusCode) ? `: ${first(d.errorType, d.code, d.statusCode)}` : ""}` });
        break;
      case "workflow.job_result":
        if (d.result && !/success|skipped/.test(d.result)) T.retries.push({ i: e.i, t: e.t, rec: k, session: s.id, kind: "job-failure", label: `Job ${str(d.jobId) || "?"}: ${d.result}` });
        break;
      default: break;
    }
    // Character footprints: measured sizes only (never tokens).
    const fp = FOOTPRINT[e.type];
    if (fp) {
      const sz = size(d, "content") || size(d, "prompt") || size(d, "text");
      if (sz && sz.chars != null) T.footprint.push({ i: e.i, t: e.t, rec: k, session: s.id, part: fp, chars: sz.chars, bytes: sz.bytes, source: `${e.type} ${sz.source}` });
    }
  }
  const FOOTPRINT = {
    "prompt.system": "system prompt", "system.message": "system messages", "prompt.user": "user prompt", "user.message": "user messages",
    "assistant.message": "generated content", "assistant.reasoning": "reasoning", "history.retrieval": "retrieved context", "skill.context_delivered_ref": "skill context",
  };

  function security(T, e, s, kind, severity, label, extra) {
    const x = { index: T.security.length, i: e.i, t: e.t, rec: e.rec, session: s.id, kind, severity, label, ...extra };
    T.security.push(x);
    if (!T.byEvent.has(e.i)) T.byEvent.set(e.i, { kind: "security", index: x.index });
    return x;
  }

  function finish(T) {
    const S = T.sessionIndex;
    // Session tree, depths and extents.
    for (const s of T.sessions) {
      if (!Number.isFinite(s.start)) { s.start = 0; s.end = 0; }
      if (s.lifetime) { s.start = Math.min(s.start, s.lifetime.start); if (s.lifetime.end != null) s.end = Math.max(s.end, s.lifetime.end); }
      if (s.parent && S.get(s.parent)) S.get(s.parent).children.push(s.id);
      if ((s.kind === "agent" || s.kind === "subagent") && s.completed !== true) s.open = true;
    }
    const depth = s => (s.parent && S.get(s.parent) ? depth(S.get(s.parent)) + 1 : 0);
    for (const s of T.sessions) s.depth = depth(s);
    // Parent extents cover their children.
    for (const s of [...T.sessions].sort((a, b) => b.depth - a.depth)) {
      const p = s.parent && S.get(s.parent);
      if (p) { p.start = Math.min(p.start, s.start); p.end = Math.max(p.end, s.end); }
    }
    // Agent metrics from session.result are per definition: attach to the definition's sessions, never summed twice.
    for (const run of T.sessions.filter(s => s.kind === "run")) {
      const rs = T.sessions.filter(s => s.rec === run.rec);
      const am = rs.find(s => s.label === "main" && s.kind === "agent");
      if (am?.recorded?.shutdownAic) run.recorded.shutdownAic = am.recorded.shutdownAic;
    }
    // Calls: windows and context series per agent session.
    T.calls.sort((a, b) => a.t - b.t || a.i - b.i);
    T.calls.forEach((c, n) => { c.index = n; T.byEvent.set(c.i, { kind: "call", index: n }); if (c.fw != null) T.byEvent.set(c.fw, { kind: "call", index: n }); });
    for (const c of T.calls) {
      if (c.window == null && c.model && T.windows?.has(c.model)) { c.window = T.windows.get(c.model); c.windowSource = "model.inventory"; }
      const s = S.get(c.session);
      if (c.model) { if (!s.models.includes(c.model)) s.models.push(c.model); s.model = s.model || c.model; }
      if (c.tokens && c.source === "context.inference" && c.purpose !== "auxiliary") {
        const series = T.context.series[c.session] ||= [];
        const prev = series[series.length - 1];
        const point = { t: c.t, call: c.index, tokens: c.tokens.prompt, output: c.tokens.output, cacheRead: c.tokens.cacheRead, window: c.window, windowSource: c.windowSource, conversation: c.conversation, purpose: c.purpose };
        if (prev && c.conversation && prev.conversation && c.conversation !== prev.conversation)
          T.context.resets.push({ t: c.t, rec: c.rec, session: c.session, from: prev.conversation, to: c.conversation, call: c.index, evidence: "context.inference.conversationId changed" });
        else if (prev && point.tokens < prev.tokens * 0.8 && !T.context.compactions.some(x => x.session === c.session && x.t >= prev.t && x.t <= c.t))
          T.context.observations.push({ t: c.t, rec: c.rec, session: c.session, kind: "context-drop", from: prev.tokens, to: point.tokens, call: c.index, label: "Observed context drop; cause not recorded" });
        series.push(point);
      }
    }
    // Model transitions within a session; unexplained when no routing record of that session is near.
    for (const [sid, series] of Object.entries(groupBy(T.calls.filter(c => c.model), c => c.session))) {
      for (let n = 1; n < series.length; n++) if (series[n].model !== series[n - 1].model) {
        const c = series[n];
        const explained = T.routing.some(r => r.session === sid && Math.abs(r.t - c.t) < 10e3);
        T.transitions.push({ t: c.t, rec: c.rec, session: sid, from: series[n - 1].model, to: c.model, call: c.index, explained });
      }
    }
    // Tools left open: incomplete telemetry; extent ends with their session.
    for (const x of T.tools) if (x.t1 == null) { x.t1 = Math.max(x.t, S.get(x.session).end); x.open = true; }
    for (const r of T.mcp.rpc) if (r.t1 == null) { r.t1 = r.t; r.open = true; }
    // Tool -> MCP rpc linkage by server and time containment (recorded tool server; time overlap is the link).
    for (const r of T.mcp.rpc) {
      const tool = T.tools.find(x => x.server === r.server && x.rec === r.rec && x.t <= r.t + 1 && x.t1 + 1 >= r.t && (!r.tool || x.name.endsWith(r.tool)));
      if (tool) { r.toolIndex = tool.index; (tool.rpc ||= []).push(r.index); }
    }
    // Network blocks: tools running at that time are candidates, marked as temporal overlap, not causality.
    for (const x of T.security) if (x.kind === "network-block") {
      x.overlap = T.tools.filter(tl => tl.rec === x.rec && tl.t <= x.t && tl.t1 >= x.t).slice(0, 5).map(tl => tl.index);
      x.cause = x.overlap.length ? "temporal overlap with running tools (not recorded causality)" : null;
    }
    // Metrics: exclusive per session, inclusive over descendants (each call belongs to exactly one session).
    for (const s of T.sessions) s.metrics = zeroMetrics();
    for (const c of T.calls) addCallMetrics(S.get(c.session).metrics, c);
    for (const x of T.tools) { const m = S.get(x.session).metrics; m.tools++; m.toolFailures += x.ok === false ? 1 : 0; m.argChars += x.args?.chars || 0; m.resultChars += x.result?.chars || 0; }
    for (const x of T.security) S.get(x.session).metrics.security++;
    for (const x of T.retries) S.get(x.session).metrics.errors++;
    for (const s of T.sessions) {
      s.metrics.busyMs = mergeIntervals(s.busy).reduce((a, [x, y]) => a + (y - x), 0);
      s.busy = mergeIntervals(s.busy).slice(0, 512);
      s.metrics.durationMs = Math.max(0, s.end - s.start);
    }
    const incl = s => {
      if (s.inclusive) return s.inclusive;
      const m = { ...s.metrics };
      for (const id of s.children) { const c = incl(S.get(id)); for (const key of SUMMABLE) m[key] += c[key]; }
      return (s.inclusive = m);
    };
    for (const s of T.sessions) incl(s);
    for (const s of T.sessions) {
      const ex = s.metrics, inc = s.inclusive;
      s.cost = {
        exclusive: ex.costN ? cost(ex.aic, "derived", "sum of recorded per-call AIC", { calls: ex.calls, missing: ex.calls - ex.costN }) : cost(null, "unavailable", "no per-call AIC recorded", { calls: ex.calls }),
        inclusive: inc.costN ? cost(inc.aic, "derived", "sum of recorded per-call AIC incl. descendants", { calls: inc.calls, missing: inc.calls - inc.costN }) : cost(null, "unavailable", "no per-call AIC recorded", { calls: inc.calls }),
      };
    }
    // Recorded definition-level totals (session.result.agentMetrics) for comparison against derived sums.
    T.definitions = [];
    for (const s of T.sessions.filter(x => x.kind === "run")) {
      const ev = T.events.filter(e => e.rec === s.rec && e.type === "session.result" && isObj(e.data.agentMetrics));
      for (const e of ev) for (const [name, m] of Object.entries(e.data.agentMetrics)) if (isObj(m) && num(m.totalNanoAiu) != null && !T.definitions.some(d => d.rec === s.rec && d.name === name))
        T.definitions.push({ rec: s.rec, name, instances: T.sessions.filter(x => x.rec === s.rec && (name === "main" ? x.label === "main" && x.kind === "agent" : x.definition === name)).map(x => x.id), cost: cost(num(m.totalNanoAiu) / 1e9, "recorded", "session.result.agentMetrics.totalNanoAiu", { scope: "exclusive per agent definition" }) });
    }
    // Run-level cost summary: derived per-call sum plus every recorded total, never added together.
    T.cost = T.recordings.map(r => {
      const run = S.get(`r${r.rec}`);
      const recorded = [];
      if (run.recorded.shutdownAic) recorded.push({ label: "Agent session total", ...run.recorded.shutdownAic });
      const aic = num(r.meta?.aic);
      if (aic != null) recorded.push({ label: "Workflow run (gh aw logs)", ...cost(aic, "recorded", "gh aw logs run record aic", { scope: "workflow run" }) });
      return { rec: r.rec, derived: run.cost.inclusive, recorded, definitions: T.definitions.filter(d => d.rec === r.rec) };
    });
    // Models catalog.
    const models = new Map();
    for (const c of T.calls) {
      const id = c.model || "(unrecorded)";
      const m = models.get(id) || models.set(id, { id, calls: 0, input: 0, output: 0, cacheRead: 0, cacheWrite: 0, aic: 0, costN: 0, latencyMs: 0, latencyN: 0, window: null, sessions: [] }).get(id);
      m.calls++;
      if (c.tokens) { m.input += c.tokens.prompt; m.output += c.tokens.output; m.cacheRead += c.tokens.cacheRead; m.cacheWrite += c.tokens.cacheWrite; }
      if (c.cost.value != null) { m.aic += c.cost.value; m.costN++; }
      if (c.latencyMs != null) { m.latencyMs += c.latencyMs; m.latencyN++; }
      m.window = m.window || c.window;
      if (!m.sessions.includes(c.session)) m.sessions.push(c.session);
    }
    T.models = [...models.values()].sort((a, b) => b.calls - a.calls);
    // Phases.
    T.phases = T.sessions.filter(s => s.kind === "phase").map(s => ({ rec: s.rec, name: s.label, session: s.id, start: s.start, end: s.end })).sort((a, b) => a.start - b.start);
    // Significance: the costliest calls and the largest payloads are flagged so tracks can emphasize them.
    flagTop(T.calls, c => c.cost.value ?? (c.tokens ? c.tokens.prompt / 1e5 : 0));
    flagTop(T.tools, x => x.result?.chars || 0);
    for (const c of T.calls) c.sig = c.cost.value ?? (c.tokens ? c.tokens.prompt / 1e5 : 0);
    for (const x of T.tools) x.sig = (x.result?.chars || 0) + (x.args?.chars || 0);
    for (const x of T.security) x.sig = x.severity === "blocked" || x.severity === "threat" ? 3 : x.severity === "intervention" ? 2 : 1;
    T.network.forEach(n => { n.sig = n.verdict === "blocked" ? 2 : 0; });
    for (const s of T.sessions) s.sig = s.inclusive.aic || s.inclusive.calls;
    // Prefix arrays for stateAt().
    T.context.seriesT = Object.fromEntries(Object.entries(T.context.series).map(([sid, xs]) => [sid, xs.map(p => p.t)]));
    T.callT = T.calls.map(c => c.t);
    T.callPrefix = [zeroTotals()];
    for (const c of T.calls) { const p = { ...T.callPrefix[T.callPrefix.length - 1] }; addTotals(p, c); T.callPrefix.push(p); }
    T.toolsByT = [...T.tools].sort((a, b) => a.t - b.t);
    T.toolT = T.toolsByT.map(x => x.t);
    T.securityT = T.security.map(x => x.t).sort((a, b) => a - b);
    T.blockedT = T.security.filter(x => x.severity === "blocked").map(x => x.t).sort((a, b) => a - b);
    T.networkT = T.network.map(x => x.t);
    T.concurrency = concurrency(T);
    T.capabilities = capabilities(T);
  }

  const SUMMABLE = ["calls", "input", "output", "cacheRead", "cacheWrite", "reasoning", "aic", "costN", "tools", "toolFailures", "argChars", "resultChars", "security", "errors", "busyMs"];
  const zeroMetrics = () => ({ calls: 0, input: 0, output: 0, cacheRead: 0, cacheWrite: 0, reasoning: 0, aic: 0, costN: 0, tools: 0, toolFailures: 0, argChars: 0, resultChars: 0, security: 0, errors: 0, busyMs: 0, durationMs: 0, peakContext: 0 });
  function addCallMetrics(m, c) {
    m.calls++;
    if (c.tokens) { m.input += c.tokens.prompt; m.output += c.tokens.output; m.cacheRead += c.tokens.cacheRead; m.cacheWrite += c.tokens.cacheWrite; m.reasoning += c.tokens.reasoning || 0; m.peakContext = Math.max(m.peakContext, c.tokens.prompt); }
    if (c.cost.value != null) { m.aic += c.cost.value; m.costN++; }
  }
  const zeroTotals = () => ({ calls: 0, input: 0, output: 0, cacheRead: 0, cacheWrite: 0, aic: 0, costN: 0 });
  function addTotals(p, c) {
    p.calls++;
    if (c.tokens) { p.input += c.tokens.prompt; p.output += c.tokens.output; p.cacheRead += c.tokens.cacheRead; p.cacheWrite += c.tokens.cacheWrite; }
    if (c.cost.value != null) { p.aic += c.cost.value; p.costN++; }
  }
  function mergeIntervals(list) {
    const xs = list.filter(([a, b]) => b >= a).sort((a, b) => a[0] - b[0]);
    const out = [];
    for (const [a, b] of xs) { const l = out[out.length - 1]; if (l && a <= l[1]) l[1] = Math.max(l[1], b); else out.push([a, b]); }
    return out;
  }
  function groupBy(xs, f) { const o = {}; for (const x of xs) (o[f(x)] ||= []).push(x); return o; }
  function flagTop(xs, f) {
    const k = Math.max(1, Math.ceil(xs.length * 0.05));
    const top = xs.filter(x => f(x) > 0).sort((a, b) => f(b) - f(a)).slice(0, Math.min(5, k));
    for (const x of top) x.flag = true;
  }
  function concurrency(T) {
    const pts = [];
    for (const s of T.sessions) if (s.kind === "agent" || s.kind === "subagent") { pts.push([s.start, 1]); pts.push([s.end, -1]); }
    pts.sort((a, b) => a[0] - b[0] || b[1] - a[1]);
    let cur = 0, peak = 0;
    for (const [, d] of pts) { cur += d; peak = Math.max(peak, cur); }
    const tp = [];
    for (const x of T.tools) { tp.push([x.t, 1]); tp.push([x.t1, -1]); }
    tp.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    let ct = 0, peakTools = 0;
    for (const [, d] of tp) { ct += d; peakTools = Math.max(peakTools, ct); }
    return { agents: peak, tools: peakTools };
  }

  function capabilities(T) {
    const agents = T.sessions.filter(s => s.kind === "subagent");
    const nested = agents.some(s => T.sessionIndex.get(s.parent)?.kind === "subagent");
    const maxResult = Math.max(0, ...T.tools.map(x => x.result?.chars || 0));
    const diag = T.recordings.map(r => r.diagnostics);
    const C = [
      ["delegation", "Subagents", agents.length], ["nested", "Nested delegation", nested ? 1 : 0], ["concurrency", "Concurrent agents", T.concurrency.agents > 1 ? T.concurrency.agents : 0],
      ["models", "Multiple models", T.models.filter(m => m.id !== "(unrecorded)").length > 1 ? T.models.length : 0], ["routing", "Routing decisions", T.routing.length],
      ["transitions", "Model transitions", T.transitions.length], ["inference", "Inference calls", T.calls.length],
      ["cost", "Recorded per-call cost", T.calls.filter(c => c.cost.kind === "recorded").length], ["context", "Context series", Object.keys(T.context.series).length],
      ["window", "Context window size", T.calls.filter(c => c.window).length], ["compaction", "Compactions", T.context.compactions.length], ["reset", "Context resets", T.context.resets.length],
      ["footprint", "Character footprint", T.footprint.length], ["tools", "Tool calls", T.tools.length], ["mcp", "MCP calls", T.tools.filter(x => x.server).length + T.mcp.rpc.length],
      ["definitions", "Tool definition counts", T.mcp.definitions.length], ["largePayload", "Large tool result (≥ 20k chars)", maxResult >= 20000 ? maxResult : 0],
      ["network", "Network decisions", T.network.length], ["blocked", "Blocked operations", T.security.filter(x => x.severity === "blocked").length],
      ["security", "Security decisions", T.security.length], ["safeOutputs", "Safe outputs", T.safeOutputs.length], ["retries", "Errors and retries", T.retries.length],
      ["longRunning", "Long-running (≥ 30 min)", T.duration >= 30 * 60e3 ? Math.round(T.duration / 60e3) : 0],
      ["incomplete", "Incomplete telemetry", diag.reduce((a, d) => a + d.malformed + (d.truncatedTail ? 1 : 0), 0) + T.sessions.filter(s => s.open).length + T.tools.filter(x => x.open).length],
    ];
    return C.map(([id, label, evidence]) => ({ id, label, supported: evidence > 0, evidence }));
  }

  // ---------- query ----------
  const COLLECTIONS = {
    events: T => T.events, calls: T => T.calls, tools: T => T.tools, rpc: T => T.mcp.rpc, network: T => T.network, security: T => T.security,
    safeOutputs: T => T.safeOutputs, retries: T => T.retries, routing: T => T.routing, transitions: T => T.transitions, sessions: T => T.sessions,
    compactions: T => T.context.compactions, resets: T => T.context.resets, observations: T => T.context.observations, footprint: T => T.footprint,
    definitions: T => T.mcp.definitions, context: T => Object.values(T.context.series).flat().map(p => ({ ...p, session: T.calls[p.call].session, rec: T.calls[p.call].rec })),
  };
  const PROJECT = {
    events: e => ({ i: e.i, t: e.t, rec: e.rec, type: e.type, cat: e.cat, session: e.session, known: e.known, anchored: e.anchored }),
    sessions: s => ({ id: s.id, kind: s.kind, label: s.label, parent: s.parent, relation: s.relation, depth: s.depth, start: s.start, end: s.end, model: s.model, open: !!s.open, metrics: s.metrics, cost: s.cost }),
  };
  const get = (x, f) => f.split(".").reduce((v, k) => (v == null ? undefined : v[k]), x);
  const inList = (v, w) => (Array.isArray(w) ? w.includes(v) : v === w);
  const extent = x => [x.t ?? x.start ?? 0, x.t1 ?? x.end ?? x.t ?? x.start ?? 0];

  function descendants(T, id) {
    const out = new Set();
    const walk = sid => { if (out.has(sid)) return; out.add(sid); for (const c of T.sessionIndex.get(sid)?.children || []) walk(c); };
    walk(id);
    return out;
  }

  /** Builds the item predicate for a `where` clause. */
  function predicate(T, w = {}) {
    const sess = w.session ? (w.descendants === false ? new Set([w.session]) : descendants(T, w.session)) : null;
    const text = w.text ? String(w.text).toLowerCase() : null;
    return x => {
      if (w.rec != null && x.rec !== w.rec) return false;
      if (w.cat && !inList(x.cat, w.cat)) return false;
      if (w.type && !(Array.isArray(w.type) ? w.type : [w.type]).some(t => t.endsWith("*") ? String(x.type).startsWith(t.slice(0, -1)) : x.type === t)) return false;
      if (sess && !sess.has(x.session ?? x.id)) return false;
      if (w.model && x.model !== w.model) return false;
      if (w.tool && x.name !== w.tool && x.tool !== w.tool) return false;
      if (w.server && x.server !== w.server) return false;
      if (w.kind && !inList(x.kind, w.kind)) return false;
      if (w.flag && !x.flag) return false;
      if (w.severity && !inList(x.severity, w.severity)) return false;
      if (w.verdict && !inList(x.verdict, w.verdict)) return false;
      if (w.ok != null && x.ok !== w.ok) return false;
      if (text && ![x.type, x.name, x.model, x.host, x.label, x.server, x.kind, x.session].some(v => v && String(v).toLowerCase().includes(text))) return false;
      return true;
    };
  }

  /**
   * Declarative query. q = { from, where, range:[t0,t1], asOf, groupBy, measures:{name:[op, field]}, bins:{n, range,
   * cumulative, occupancy}, items:{limit, sort, desc, fields} }. Results are cached (bounded LRU).
   */
  function query(T, q = {}) {
    const key = JSON.stringify(q);
    const hit = T.cache.get(key);
    if (hit) { T.cache.delete(key); T.cache.set(key, hit); return hit; }
    const res = runQuery(T, q);
    T.cache.set(key, res);
    if (T.cache.size > 64) T.cache.delete(T.cache.keys().next().value);
    return res;
  }

  function measure(xs, measures) {
    const out = {};
    for (const [name, [op, field]] of Object.entries(measures || {})) {
      const vals = op === "count" && !field ? null : xs.map(x => num(get(x, field))).filter(v => v != null);
      let v;
      switch (op) {
        case "count": v = field ? vals.length : xs.length; break;
        case "sum": v = vals.reduce((a, b) => a + b, 0); break;
        case "max": v = vals.length ? Math.max(...vals) : null; break;
        case "min": v = vals.length ? Math.min(...vals) : null; break;
        case "avg": v = vals.length ? vals.reduce((a, b) => a + b, 0) / vals.length : null; break;
        case "last": v = vals.length ? vals[vals.length - 1] : null; break;
        default: v = null;
      }
      out[name] = { value: v, n: vals ? vals.length : xs.length, missing: vals ? xs.length - vals.length : 0 };
    }
    return out;
  }

  function runQuery(T, q) {
    const coll = COLLECTIONS[q.from || "events"];
    if (!coll) return { error: `unknown collection ${q.from}`, total: 0 };
    const test = predicate(T, q.where);
    const [r0, r1] = q.range || [-Infinity, Infinity];
    const asOf = q.asOf ?? Infinity;
    let xs = coll(T).filter(x => { const [a, b] = extent(x); return a <= asOf && a <= r1 && b >= r0 && test(x); });
    const res = { from: q.from || "events", total: xs.length, totals: measure(xs, q.measures) };
    if (q.groupBy) {
      const g = new Map();
      // groupBy: a field path, or a list of paths for a composite key ("server › tool"); parts are kept per group.
      const keyOf = Array.isArray(q.groupBy) ? (x => q.groupBy.map(f => get(x, f) ?? "(none)").join(" › ")) : (x => get(x, q.groupBy) ?? "(none)");
      for (const x of xs) { const k = keyOf(x); (g.get(k) || g.set(k, []).get(k)).push(x); }
      let groups = [...g.entries()].map(([key, items]) => ({ key, ...(Array.isArray(q.groupBy) ? { parts: q.groupBy.map(f => get(items[0], f) ?? null) } : {}), count: items.length, measures: measure(items, q.measures) }));
      const by = q.groupSort ? (a => a.measures[q.groupSort]?.value || 0) : (a => a.count);
      groups.sort((a, b) => by(b) - by(a));
      if (groups.length > (q.groupLimit || 50)) {
        const rest = groups.slice((q.groupLimit || 50) - 1);
        groups = groups.slice(0, (q.groupLimit || 50) - 1);
        groups.push({ key: "(other)", count: sum(rest, x => x.count), aggregated: rest.length, measures: measure(rest.flatMap(r => g.get(r.key)), q.measures) });
      }
      res.groups = groups;
    }
    if (q.bins) {
      const [b0, b1] = q.bins.range || (Number.isFinite(r0) && Number.isFinite(r1) ? [r0, r1] : [0, T.duration || 1]);
      const n = Math.max(1, Math.min(2000, q.bins.n || 60));
      const w = Math.max(1e-9, (b1 - b0) / n);
      const bins = Array.from({ length: n }, (_, j) => ({ t0: b0 + j * w, t1: b0 + (j + 1) * w, count: 0, items: [], busyMs: 0, aggregated: true }));
      for (const x of xs) {
        const [a, b] = extent(x);
        const j = Math.min(n - 1, Math.max(0, Math.floor((a - b0) / w)));
        if (a >= b0 && a <= b1) { bins[j].count++; bins[j].items.push(x); }
        if (q.bins.occupancy) for (let m = Math.max(0, Math.floor((a - b0) / w)); m < n && bins[m].t0 < b; m++) bins[m].busyMs += Math.max(0, Math.min(b, bins[m].t1) - Math.max(a, bins[m].t0));
      }
      const acc = {};
      res.bins = bins.map(bin => {
        const m = measure(bin.items, q.measures);
        if (q.bins.cumulative) for (const [k2, v] of Object.entries(m)) { acc[k2] = (acc[k2] || 0) + (v.value || 0); m[k2] = { ...v, cumulative: acc[k2] }; }
        const out = { t0: bin.t0, t1: bin.t1, count: bin.count, measures: m, aggregated: true };
        if (q.bins.occupancy) out.busyMs = bin.busyMs;
        return out;
      });
    }
    if (q.items !== false && (q.items || (!q.groupBy && !q.bins))) {
      const it = q.items || {};
      const limit = Math.max(0, it.limit ?? 200);
      const proj = PROJECT[res.from] && !it.raw ? PROJECT[res.from] : x => x;
      let pick = xs;
      if (xs.length > limit) {
        // Semantic zoom: past the limit, keep the most significant individual observations.
        // An explicit non-time sort ("top N by cost") ranks by that key; otherwise keep the most significant.
        const byKey = it.sort && it.sort !== "t", dir = byKey && !it.desc ? -1 : 1;
        const rank = byKey ? (x => { const v = num(get(x, it.sort)); return v == null ? -Infinity : v * dir; }) : (x => x.sig || 0);
        pick = [...xs].sort((a, b) => { const d = rank(b) - rank(a); return Number.isNaN(d) ? 0 : d; }).slice(0, limit);
        res.truncated = true;
      }
      const sortKey = it.sort || "t";
      pick = [...pick].sort((a, b) => { const va = get(a, sortKey) ?? 0, vb = get(b, sortKey) ?? 0; return (va > vb ? 1 : va < vb ? -1 : 0) * (it.desc ? -1 : 1); });
      res.items = pick.map(x => { const p = proj(x); return it.fields ? Object.fromEntries(it.fields.map(f => [f, get(p, f)])) : p; });
    }
    return res;
  }

  // ---------- state reconstruction ----------
  /** Execution state at logical time tMs (ms since trace start). Bounded output; O(log n + sessions). */
  function stateAt(T, tMs, view = {}) {
    const t = Math.max(0, Math.min(tMs, T.duration));
    const cursor = upper(T.eventT, tMs);
    const ci = upper(T.callT, tMs);
    const totals = { ...T.callPrefix[ci], tools: upper(T.toolT, tMs), security: upper(T.securityT, tMs), blocked: upper(T.blockedT, tMs), network: upper(T.networkT, tMs) };
    const active = T.sessions.filter(s => (s.kind === "agent" || s.kind === "subagent") && s.start <= tMs && (tMs <= s.end || s.open && tMs >= s.start)).map(s => s.id);
    const running = [];
    for (let j = upper(T.toolT, tMs) - 1; j >= 0 && running.length < 16 && j >= upper(T.toolT, tMs) - 400; j--) {
      const x = T.toolsByT[j];
      if (x.t1 > tMs) running.push(x.index);
    }
    const contextNow = {};
    for (const [sid, series] of Object.entries(T.context.series)) {
      const j = upper(T.context.seriesT[sid], tMs) - 1;
      if (j >= 0) contextNow[sid] = { tokens: series[j].tokens, window: series[j].window, windowSource: series[j].windowSource, call: series[j].call, t: series[j].t };
    }
    const filter = view.filter ? predicate(T, view.filter) : null;
    const recent = [];
    for (let j = cursor - 1; j >= 0 && recent.length < 12 && cursor - j < 2000; j--) {
      const e = T.events[j];
      if (!filter || filter(e)) recent.push(PROJECT.events(e));
    }
    const phase = {};
    for (const p of T.phases) if (p.start <= tMs && tMs <= p.end) phase[p.rec] = p.name;
    return { t, cursor, total: T.events.length, totals, active, running, context: contextNow, recent, phase, selection: view.selection || null, filter: view.filter || null };
  }

  // ---------- inspection ----------
  const RECORDS = { call: "calls", tool: "tools", rpc: "rpc", network: "network", security: "security", safeOutput: "safeOutputs", compaction: "compactions" };
  /** Detail for { event } | { call } | { tool } | { session } | { rpc } ... with linked records. */
  function inspect(T, ref) {
    if (!ref) return null;
    let event = null, kind = null, rec = null;
    if (ref.event != null) {
      event = T.events[ref.event];
      if (!event) return null;
      const link = T.byEvent.get(event.i);
      if (link) { kind = link.kind; rec = COLLECTIONS[RECORDS[kind]](T)[link.index]; }
    } else if (ref.session != null) {
      const s = T.sessionIndex.get(ref.session);
      if (!s) return null;
      return {
        kind: "session", session: { ...PROJECT.sessions(s), children: s.children, evidence: s.evidence, lifetime: s.lifetime, models: s.models, recorded: s.recorded, inclusive: s.inclusive, busy: s.busy.slice(0, 64), definition: s.definition },
        path: ancestry(T, s.id), context: T.context.series[s.id] ? T.context.series[s.id].length : 0,
      };
    } else {
      for (const k of Object.keys(RECORDS)) if (ref[k] != null) { kind = k; rec = COLLECTIONS[RECORDS[k]](T)[ref[k]]; break; }
      if (!rec) return null;
      event = T.events[rec.i ?? rec.i0 ?? rec.request?.i ?? rec.execution?.i ?? 0];
    }
    const at = rec?.t ?? event.t;
    const sid = rec?.session ?? event.session;
    const series = T.context.series[sid] || [];
    const j = upper(T.context.seriesT[sid] || [], at) - 1;
    const linked = {};
    if (kind === "tool" && rec) {
      if (rec.delegate) linked.delegate = rec.delegate;
      if (rec.rpc) linked.rpc = rec.rpc;
      const next = T.calls.find(c => c.session === rec.session && c.t >= rec.t1);
      if (next) linked.nextCall = next.index;
    }
    if (kind === "call" && rec) {
      linked.tools = T.tools.filter(x => x.session === rec.session && x.t >= rec.t && x.t <= rec.t + 1).map(x => x.index).slice(0, 16);
      const prev = T.tools.filter(x => x.session === rec.session && x.t1 <= rec.t).slice(-3).map(x => x.index);
      linked.precedingTools = prev;
    }
    return {
      kind: kind || "event", event: event ? { ...PROJECT.events(event), id: event.id, parentId: event.parentId, phase: event.phase, component: event.component, line: event.line, data: event.data } : null,
      record: rec || null, session: sid, path: ancestry(T, sid), context: j >= 0 ? series[j] : null, linked,
      category: CATEGORIES.find(c => c.id === (event?.cat || "other")),
    };
  }
  function ancestry(T, sid) {
    const out = [];
    for (let s = T.sessionIndex.get(sid); s; s = s.parent ? T.sessionIndex.get(s.parent) : null) out.unshift({ id: s.id, label: s.label, kind: s.kind });
    return out;
  }

  /** Serializable overview for clients: everything except per-event payloads. */
  function structure(T) {
    const cats = {};
    for (const e of T.events) cats[e.cat] = (cats[e.cat] || 0) + 1;
    return {
      id: T.id, spec: T.spec, formatVersion: T.formatVersion, align: T.align, epoch: T.epoch, duration: T.duration, events: T.events.length,
      recordings: T.recordings, sessions: T.sessions.map(s => ({ ...PROJECT.sessions(s), children: s.children, evidence: s.evidence, lifetime: s.lifetime, models: s.models, inclusive: s.inclusive, recorded: s.recorded, definition: s.definition, busy: s.busy.slice(0, 256), mode: s.mode || null, modelSource: s.modelSource || null })),
      categories: CATEGORIES.map(c => ({ ...c, count: cats[c.id] || 0 })), models: T.models, phases: T.phases, cost: T.cost, capabilities: T.capabilities,
      concurrency: T.concurrency, counts: { calls: T.calls.length, tools: T.tools.length, rpc: T.mcp.rpc.length, network: T.network.length, security: T.security.length, safeOutputs: T.safeOutputs.length, retries: T.retries.length, routing: T.routing.length, compactions: T.context.compactions.length, resets: T.context.resets.length },
      servers: T.mcp.servers, definitions: T.mcp.definitions, footprint: summarizeFootprint(T), notes: T.notes.slice(0, 50),
      catalogs: {
        tools: [...new Set(T.tools.map(x => x.name))].sort(), hosts: [...new Set(T.network.map(x => x.host))].sort(), types: [...new Set(T.events.map(e => e.type))].sort(),
        models: T.models.map(m => m.id),
      },
    };
  }
  function summarizeFootprint(T) {
    const g = {};
    for (const f of T.footprint) { const k = `${f.rec}|${f.session}|${f.part}`; (g[k] ||= { rec: f.rec, session: f.session, part: f.part, chars: 0, bytes: 0, n: 0 }); g[k].chars += f.chars; g[k].bytes += f.bytes || 0; g[k].n++; }
    for (const x of T.tools) {
      for (const [part, sz] of [["tool arguments", x.args], ["tool results", x.result]]) if (sz?.chars != null) {
        const k = `${x.rec}|${x.session}|${part}`;
        (g[k] ||= { rec: x.rec, session: x.session, part, chars: 0, bytes: 0, n: 0 });
        g[k].chars += sz.chars; g[k].bytes += sz.bytes || 0; g[k].n++;
      }
    }
    return Object.values(g);
  }

  // ---------- replay model (micro-simulator) ----------
  const JSON_T = { json: [1, "string"] };
  /**
   * The replay model definition for CracktroSim.simulator(). Logical time is seconds since the trace start; one step
   * consumes every event recorded at the next instant. Commands are read-only: they never alter the replay timeline.
   * @param {{ fetch?: (url: string) => Promise<string> }} [env]
   */
  function simDef(env = {}) {
    const load = env.fetch || (async url => { const r = await fetch(url); if (!r.ok) throw new Error(`${url}: HTTP ${r.status}`); return r.text(); });
    const json = h => ({ request: "Json", response: "Json", readonly: true, handle: (s, req, ctx) => ({ json: JSON.stringify(h(s, req.json ? JSON.parse(req.json) : {}, ctx) ?? null) }) });
    const watchResults = (s, time) => {
      const out = {};
      for (const [name, q] of Object.entries(s.view.watches)) {
        const asOf = q.live === false ? undefined : time * 1000;
        const ck = `${name}|${s.k}|${q.live === false ? "" : Math.floor(asOf / 50)}`;
        let r = s.watchCache.get(name);
        if (!r || r.key !== ck) { r = { key: ck, value: query(s.trace, { ...q, live: undefined, asOf }) }; s.watchCache.set(name, r); }
        out[name] = r.value;
      }
      return out;
    };
    return {
      service: "cracktro.uas.v1.Replay",
      model: "discrete-event",
      capabilities: { deterministic: true, checkpointing: true, backwardSeek: true },
      types: {
        Config: { sources: [1, "string", "repeated"], names: [2, "string", "repeated"], inline: [3, "string", "repeated"], align: [4, "string"], metas: [5, "string", "repeated"] },
        State: { time: [1, "double"], cursor: [2, "uint32"], total: [3, "uint32"], duration: [4, "double"], view: [5, "string"] },
        Json: JSON_T,
      },
      config: "Config",
      state: "State",
      async init(config) {
        const texts = [...(config.inline || [])];
        for (const url of config.sources || []) texts.push(await load(url));
        const recs = texts.map((text, k) => ({ text, name: config.names?.[k] || undefined, meta: config.metas?.[k] ? JSON.parse(config.metas[k]) : undefined }));
        const trace = build(recs, { align: config.align === "start" ? "start" : "absolute" });
        return { trace, k: 0, view: { selection: null, filter: null, watches: {} }, watchCache: new Map() };
      },
      peek: s => (s.k < s.trace.events.length ? s.trace.events[s.k].t / 1000 : null),
      step(s) {
        const ev = s.trace.events;
        if (s.k >= ev.length) return false;
        const t = ev[s.k].t;
        while (s.k < ev.length && ev[s.k].t === t) s.k++;
        return t / 1000;
      },
      publicState: (s, at) => ({
        time: at.time, cursor: s.k, total: s.trace.events.length, duration: s.trace.duration / 1000,
        view: JSON.stringify({ ...stateAt(s.trace, at.time * 1000, s.view), watches: watchResults(s, at.time) }),
      }),
      // The trace is immutable after init(); checkpoints hold the cursor and share the trace and view by reference.
      checkpoint: s => ({ k: s.k, trace: s.trace, view: s.view, watchCache: s.watchCache }),
      restore: d => ({ k: d.k, trace: d.trace, view: d.view, watchCache: d.watchCache }),
      commands: {
        Structure: json(s => structure(s.trace)),
        Query: json((s, q) => query(s.trace, q)),
        InspectEvent: json((s, ref) => inspect(s.trace, ref)),
        Select: json((s, ref) => { s.view.selection = ref && Object.keys(ref).length ? ref : null; return s.view.selection ? inspect(s.trace, ref) : null; }),
        Filter: json((s, where) => { s.view.filter = where && Object.keys(where).length ? where : null; return s.view.filter; }),
        Watch: json((s, w) => { for (const [name, q] of Object.entries(w || {})) { if (q) s.view.watches[name] = q; else delete s.view.watches[name]; s.watchCache.delete(name); } return Object.keys(s.view.watches); }),
        StateAt: json((s, r) => stateAt(s.trace, (r.time || 0) * 1000, s.view)),
      },
    };
  }

  /**
   * Worker bootstrap: inside a Cracktro micro-simulator worker (engine/sim.js injects `CracktroSim`), loading this file
   * as the model script registers the replay model. Elsewhere it does nothing.
   */
  function autoRegister(scope) {
    if (!scope || typeof scope.document !== "undefined" || typeof scope.importScripts !== "function") return null;
    if (scope.CracktroSim && typeof scope.CracktroSim.simulator === "function") return scope.CracktroSim.simulator(simDef());
    return null;
  }

  /**
   * Window side: a replay simulator handle (CracktroSim.create) whose model is this very script, so parsing, indexing
   * and replay run only in the worker. `model` defaults to the URL this script was loaded from.
   * @param {{ model?: string, config: any, name?: string, slide?: string, worker?: () => any, timeout?: number }} opts
   */
  function connect(opts) {
    const Sim = root.CracktroSim;
    if (!Sim || typeof Sim.create !== "function") throw new Error("CracktroUAS.connect needs engine/sim.js (window.CracktroSim) loaded first");
    const model = opts.worker ? undefined : opts.model || SELF_URL;
    if (!opts.worker && !model) throw new Error("CracktroUAS.connect: pass `model` (the absolute URL of engine/uas.js)");
    return Sim.create({ name: opts.name || "uas", slide: opts.slide, model, worker: opts.worker, config: opts.config, timeout: opts.timeout ?? 20000, initTimeout: opts.initTimeout ?? 60000 });
  }

  return {
    SPEC_VERSION, FORMAT_VERSION, EVENT_MAP, NATIVE_TYPES, CATEGORIES, categorize, toMs, usage, size,
    parse, build, query, stateAt, inspect, structure, descendants, simDef, autoRegister, connect, SELF_URL,
  };
});
