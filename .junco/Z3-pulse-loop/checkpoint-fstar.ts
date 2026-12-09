import { spawnSync } from 'node:child_process';
import { accessSync, closeSync, constants, fstatSync, lstatSync, mkdirSync, openSync, readdirSync, readFileSync, watch, writeFileSync } from 'node:fs';
import { mkdtemp, rm, writeFile } from 'node:fs/promises';
import { constants as os } from 'node:os';
import { isAbsolute, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { dlopen } from 'bun:ffi';

export const fstarCheckpointTimeoutMs = 7_200_000;
export const timeoutExe = '/usr/bin/timeout';
export const driverPath = fileURLToPath(import.meta.url);
const budget = BigInt(fstarCheckpointTimeoutMs) * 1_000_000n;
const libc = dlopen('libc.so.6', {
  clock_gettime: { args: ['i32','ptr'], returns: 'i32' },
  prctl: { args: ['i32','u64','u64','u64','u64'], returns: 'i32' },
  waitpid: { args: ['i32','ptr','i32'], returns: 'i32' },
});
// Bun's process.hrtime has a process-local epoch; launcher processes must share the kernel clock.
const stamp = new BigInt64Array(2);
function monotonicNs() {
  if (libc.symbols.clock_gettime(1 /* CLOCK_MONOTONIC */, stamp) !== 0) throw Error('Cannot read compiler checkpoint clock');
  return stamp[0]! * 1_000_000_000n + stamp[1]!;
}
export class FstarCheckpointTimeout extends Error {
  constructor() { super('F* checkpoint timed out after 120 minutes'); }
}
export const shellQuote = (s: string) => `'${s.replaceAll("'", "'\\''")}'`;

function expire(dir: string): never {
  mkdirSync(join(dir, 'expired'), { mode: 0o700 });
  throw new FstarCheckpointTimeout();
}

function readDeadline(file: string) {
  const fd = openSync(file, constants.O_RDONLY | constants.O_NOFOLLOW | constants.O_NONBLOCK);
  try {
    const st = fstatSync(fd);
    if (!st.isFile() || st.size > 24) throw Error('Invalid F* checkpoint deadline');
    const text = readFileSync(fd, 'utf8');
    if (!/^[1-9][0-9]*$/.test(text)) throw Error('Invalid F* checkpoint deadline');
    const deadline = BigInt(text);
    if (deadline > monotonicNs() + budget) throw Error('Invalid F* checkpoint deadline');
    return deadline;
  } finally { closeSync(fd); }
}

// This file is shared only by the serial F* calls of one protected build.
function timedCommand(exe: string, dir: string, args: string[]) {
  const file = join(dir, 'deadline'), now = monotonicNs();
  let deadline = now + budget, duration = '120m';
  try { writeFileSync(file, String(deadline), { flag: 'wx', mode: 0o600 }); }
  catch (e) {
    if ((e as NodeJS.ErrnoException).code !== 'EEXIST') throw e;
    deadline = readDeadline(file);
    const ns = deadline - monotonicNs();
    if (ns <= 0n) expire(dir);
    duration = `${ns / 1_000_000_000n}.${String(ns % 1_000_000_000n).padStart(9, '0')}s`;
  }
  return { deadline, argv: ['--foreground', '--signal=KILL', '--', duration, exe, ...args] };
}

function launch(exe: string, args: string[]) {
  const child = spawnSync(exe, args, { stdio: 'inherit' });
  if (child.error) throw child.error;
  if (child.status !== null) return child.status;
  if (child.signal) return 128 + os.signals[child.signal];
  throw Error('No compiler exit status');
}

// A solver orphan can keep PowerShell's output pipe open even after an ordinary F* error.
// Adopt only this CLI's descendants, without moving F* out of the build owner's process group.
function reapCompilerChildren<T>(work: () => T): T {
  if (libc.symbols.prctl(36 /* PR_SET_CHILD_SUBREAPER */, 1n, 0n, 0n, 0n) !== 0) throw Error('Cannot own compiler descendants');
  try { return work(); }
  finally {
    // waitpid(WNOHANG) also reaps zombies. Killed parents can hand us their children.
    while (libc.symbols.waitpid(-1, null, 1) >= 0) {
      for (const tid of readdirSync('/proc/self/task')) {
        let children: string;
        try { children = readFileSync(`/proc/self/task/${tid}/children`, 'utf8').trim(); }
        catch (e) { if ((e as NodeJS.ErrnoException).code === 'ENOENT') continue; throw e; }
        for (const pid of children.split(' ').filter(Boolean).map(Number)) {
          if (libc.symbols.waitpid(pid, null, 1) !== 0) continue;
          process.kill(pid, 'SIGKILL');
          libc.symbols.waitpid(pid, null, 0);
        }
      }
    }
  }
}

function compiler(exe: string, dir: string, args: string[]) {
  try {
    if (!isAbsolute(exe) || !isAbsolute(dir)) throw Error('Compiler and control paths must be absolute');
    accessSync(exe, constants.X_OK);
    if (args.length === 1 && args[0] === '--version') return launch(exe, args);
    return reapCompilerChildren(() => {
      const { deadline, argv } = timedCommand(exe, dir, args);
      const code = launch(timeoutExe, argv);
      if (monotonicNs() >= deadline) expire(dir);
      return code;
    });
  } catch (err) {
    console.error(err instanceof Error ? err.message : String(err));
    if (!(err instanceof FstarCheckpointTimeout)) mkdirSync(join(dir, 'invalid'), { mode: 0o700 });
    return 1;
  }
}

export async function withCheckpointCompiler<T>(realExe: string, out: string, signal: AbortSignal | undefined,
  build: (compiler: string, stop: AbortSignal) => Promise<T>): Promise<T> {
  signal?.throwIfAborted();
  if (!isAbsolute(realExe)) throw Error('Pinned F* must use an absolute executable path');
  const dir = await mkdtemp(join(resolve(out), '.fstar-checkpoint-'));
  try {
    const launcher = join(dir, 'fstar'), stop = new AbortController();
    const combined = signal ? AbortSignal.any([signal, stop.signal]) : stop.signal;
    await writeFile(launcher, `#!/bin/sh\nexec ${[process.execPath, driverPath, realExe, dir].map(shellQuote).join(' ')} "$@"\n`, { flag: 'wx', mode: 0o700 });
    const check = () => {
      if (lstatSync(join(dir, 'invalid'), { throwIfNoEntry: false })) throw Error('F* checkpoint driver failed; see build.log');
      const expired = lstatSync(join(dir, 'expired'), { throwIfNoEntry: false });
      if (!expired) return;
      if (!expired.isDirectory() || readDeadline(join(dir,'deadline')) > monotonicNs()) throw Error('Invalid F* checkpoint expiry');
      throw new FstarCheckpointTimeout();
    };
    const watcher = watch(dir, () => { try { check(); } catch (e) { stop.abort(e); } });
    watcher.on('error', e => stop.abort(e));
    try {
      combined.throwIfAborted();
      // Await the owner's cleanup fence; never race the build against the abort event.
      const result = await build(launcher, combined);
      signal?.throwIfAborted(); check(); stop.signal.throwIfAborted();
      return result;
    } finally { watcher.close(); }
  } finally { await rm(dir, { recursive: true }); }
}

if (import.meta.main) process.exitCode = compiler(process.argv[2]!, process.argv[3]!, process.argv.slice(4));
