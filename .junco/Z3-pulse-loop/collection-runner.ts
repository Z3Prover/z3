import { randomUUID } from 'node:crypto';
import { closeSync, openSync, watch, writeFileSync, writeSync } from 'node:fs';
import { mkdtemp, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { tools, type tracer } from 'junco';
import { sh, type Run } from './evaluation.ts';
import { ownGroup, type OwnedGroup } from './process-group.ts';

// Native cancellation can return after killing its shell but before the shell's children exit.
// Hold the whole measured command in its own session; only release it after pinning the group.
const admission = `set -eu
dir=$1; shift
/usr/bin/mkdir "$dir/$$"
while [ ! -f "$dir/go" ]; do [ -d "$dir" ] || exit 125; /usr/bin/sleep .02; done
exec "$@"`;

type Trace = (event: tracer.DataflowProcessEvent) => void;

async function measured(binding: tools.ToolBinding, worktree: string, cmd: string[],
  options: Parameters<Run>[1], onOutput: (text: string) => void, trace?: Trace) {
  const dir = await mkdtemp(join(tmpdir(),'pulse-build-group-'));
  try {
    const shell = ['/bin/sh','-c',admission,'pulse-build',dir,'/usr/bin/env','-C',options.cwd,...cmd];
    const stop = new AbortController(), signal = options.signal ? AbortSignal.any([options.signal,stop.signal]) : stop.signal;
    let group: OwnedGroup | undefined;
    const kill = () => group?.kill();
    const watcher = watch(dir, (_, name) => {
      if (group || signal.aborted || !name || !/^[1-9]\d*$/.test(name)) return;
      try {
        // The private shell has not started any build code yet. Check its argv via the pinned handle.
        group = ownGroup(Number(name),shell);
        writeFileSync(join(dir,'go'),'',{flag:'wx',mode:0o600});
      } catch (e) { stop.abort(e); }
    });
    watcher.on('error',e => stop.abort(e));
    signal.addEventListener('abort',kill,{once:true});
    try {
      signal.throwIfAborted();
      const result = await tools.runProcess(binding.mux, {
        command:'/usr/bin/setsid', args:['--wait',...shell], cwd:worktree, principal:binding.owner,
        env:Object.fromEntries(Object.entries({...process.env,...options.env}).filter((e): e is [string,string] => e[1] !== undefined)),
        label:cmd.join(' '), signal, timeoutMs:options.timeoutMs,
      }, event => {
        // A log write is part of the build's evidence, not a best-effort trace observer.
        if (event.phase === 'output') {
          try {
            onOutput(event.text);
            if (event.stream === 'stderr') options.onStderr?.(event.text);
          } catch (error) { stop.abort(error); }
        }
        trace?.(event);
      }).catch(error => { signal.throwIfAborted(); throw error; });
      signal.throwIfAborted();
      if (result.outcome === 'timeout') throw Error(`timeout:${options.timeoutMs! / 1000}`);
      if (!group) throw Error('Measured build did not register its group');
      return { exitCode: result.exitCode };
    } finally {
      watcher.close(); signal.removeEventListener('abort',kill);
      await group?.close();
    }
  } finally { await rm(dir,{recursive:true}); }
}

/** The plain runner, still visible in the Monitor as start and end events. */
function plainTraced(trace: Trace): Run {
  return async (cmd, options) => {
    const process = randomUUID(), at = () => new Date().toISOString();
    trace({ process, at: at(), phase: 'start', label: cmd.join(' '), command: cmd[0]!, args: cmd.slice(1), cwd: options.cwd, seed: '' });
    try {
      const r = await sh(cmd, options);
      trace({ process, at: at(), phase: 'end', outcome: 'exit', exitCode: r.code });
      return r;
    } catch (e) {
      trace({ process, at: at(), phase: 'end', outcome: options.signal?.aborted ? 'cancelled' : 'error', exitCode: null, error: String(e).slice(-400) });
      throw e;
    }
  };
}

/** Host builds borrow an owner, not the worker tool's environment or CPU prefix. */
export async function withCollectionRunner<T>(collection: tools.ToolCollection | undefined,
  recorder: Parameters<tools.ToolCollection['bind']>[0], worktree: string, fn: (run: Run) => Promise<T>, trace?: Trace) {
  if (!collection) return fn(trace ? plainTraced(trace) : sh);
  const binding = collection.bind(recorder);
  const run: Run = async (cmd, options) => {
    const fd = options.log === undefined ? undefined : openSync(options.log, 'wx', 0o600);
    const chunks: string[] = [];
    try {
      const { exitCode } = await measured(binding,worktree,cmd,options,
        text => { if (fd === undefined) chunks.push(text); else writeSync(fd, text); }, trace);
      return { code: exitCode ?? -1, stdout: chunks.join(''), stderr: '' };
    } catch (error) {
      // Wait for owner teardown before removing compiler controls.
      await binding.close();
      throw error;
    } finally { if (fd !== undefined) closeSync(fd); }
  };
  try { return await fn(run); } finally { await binding.close(); }
}
