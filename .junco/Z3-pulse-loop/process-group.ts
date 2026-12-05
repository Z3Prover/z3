import { dlopen, read } from 'bun:ffi';
import { closeSync, constants, openSync, readFileSync } from 'node:fs';
import { readdir, readFile } from 'node:fs/promises';

const libc = dlopen('libc.so.6', {
  pidfd_send_signal: {args:['i32','i32','ptr','u32'],returns:'i32'},
  __errno_location: {args:[],returns:'ptr'},
});
const fields = (stat:string) => stat.slice(stat.lastIndexOf(')')+2).split(' ',4);
async function stopped(group: number) {
  for (const pid of await readdir('/proc')) {
    if (!/^\d+$/.test(pid)) continue;
    let stat: string;
    try { stat = await readFile(`/proc/${pid}/stat`,'utf8'); }
    catch (e) { if (['ENOENT','ESRCH','EACCES'].includes((e as NodeJS.ErrnoException).code!)) continue; throw e; }
    const [state,,pgid] = fields(stat);
    if (Number(pgid) === group && state !== 'Z' && state !== 'X') return false;
  }
  return true;
}

export type OwnedGroup = { kill(): void; close(): Promise<void> };
/** Called before releasing the trusted launcher. This handle targets its group, even after exit/PID reuse. */
export function ownGroup(pid: number, expectedArgv?: readonly string[]): OwnedGroup {
  if (!Number.isSafeInteger(pid) || pid <= 1) throw Error('Invalid build group');
  const fd = openSync(`/proc/${pid}`,constants.O_RDONLY|constants.O_DIRECTORY);
  let closed = false;
  const send = (sig:number) => {
    if (closed) return false;
    if (libc.symbols.pidfd_send_signal(fd,sig,null,4 /* PIDFD_SIGNAL_PROCESS_GROUP */) === 0) return true;
    const errno = read.i32(libc.symbols.__errno_location()!);
    if (errno === 3 /* ESRCH */) return false;
    throw Error(`Cannot signal owned process group (errno ${errno}; requires Linux 6.9+)`);
  };
  try {
    const proc = `/proc/self/fd/${fd}`;
    if (Number(fields(readFileSync(`${proc}/stat`,'utf8'))[2]) !== pid ||
      (expectedArgv && readFileSync(`${proc}/cmdline`,'utf8') !== expectedArgv.join('\0')+'\0') || !send(0)) throw Error('Build group is not the registered launcher');
  } catch (e) { closeSync(fd); throw e; }
  return {
    kill: () => { send(9); },
    close: async () => {
      try { while (send(9) && !await stopped(pid)) await Bun.sleep(10); }
      finally { closed = true; closeSync(fd); }
    },
  };
}
