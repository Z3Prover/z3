import { createHash, randomBytes } from 'node:crypto';
import { existsSync, lstatSync, mkdirSync, readFileSync, readdirSync, realpathSync, renameSync, rmSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { withCollectionRunner } from './collection-runner.ts';
import type { CampaignRuntime } from './continuous-types.ts';
import { rotation } from './discovery.ts';
import type { ProofExamples, Proofs } from './factory-cards.ts';
import { digest } from './publication.ts';
import { evidenceBytes, ownedDirectory, saveEvidence } from './state.ts';

type Certificates = Omit<Proofs,'examples'> & {[k:string]:unknown};
const keep = rotation.length;
const json = (file:string) => JSON.parse(evidenceBytes(file).toString('utf8'));
// Z3's CMake runs scripts/*.py from the source tree; a __pycache__ there makes the private worktree dirty.
const clean=['/usr/bin/env','-i','PATH=/usr/bin:/bin','HOME=/nonexistent','LC_ALL=C','PYTHONDONTWRITEBYTECODE=1'];
function privateDir(dir:string) {
  if ((ownedDirectory(dir,true).mode & 0o077)!==0) throw Error(`Certificate directory is not private: ${dir}`);
}

/** First rows of a sealed case ledger, for the Monitor card; the receipt stays the authority. */
function examples(work:string):ProofExamples {
  const out:ProofExamples={proved:[],open:[],openTotal:0};
  for (const line of evidenceBytes(join(work,'cases.jsonl')).toString('utf8').split('\n')) {
    if (!line) continue;
    const row=JSON.parse(line);
    if (!row.queries.length) { if (out.openTotal++<12) out.open.push({path:row.path,status:row.status,reason:row.reason??''}); continue; }
    for (const q of row.queries) {
      if (q.status==='proved') { if (out.proved.length<12) out.proved.push({path:row.path,checkIndex:q.checkIndex,unsatOrdinal:q.unsatOrdinal,bytes:q.bytes,sha256:q.sha256,verification:q.verification}); }
      else if (out.openTotal++<12) out.open.push({path:row.path,checkIndex:q.checkIndex,status:q.status});
    }
  }
  return out;
}

/** Build the proof-lane solver from the private parent; nothing from the host PATH or an older run is reused. */
export async function buildSolver(rt:CampaignRuntime):Promise<{exe:string;version:string;sha256:string;source:string}> {
  rt.signal.throwIfAborted();
  const p=rt.paths, dir=join(p.state,'solver'), build=join(dir,'build'), source=rt.parent.P;
  privateDir(p.state); mkdirSync(dir,{mode:0o700}); privateDir(dir);
  return withCollectionRunner(undefined,rt.recorder,p.worktree,async run=>{
    const step=async (args:string[],log:string,timeoutMs:number)=>{
      const r=await run([...clean,...args],{cwd:dir,signal:rt.signal,timeoutMs,log:join(dir,log)});
      rt.signal.throwIfAborted();
      if (r.code!==0) throw Error(`Solver ${log.replace('.log','')} exit ${r.code}; see ${join(dir,log)}`);
    };
    await step(['/usr/bin/cmake','-S',p.worktree,'-B',build,'-DCMAKE_BUILD_TYPE=Release'],'configure.log',10*60_000);
    await step(['/usr/bin/cmake','--build',build,'--target','shell','--parallel','8'],'build.log',90*60_000);
    const exe=join(build,'z3'), s=lstatSync(exe);
    if (!s.isFile() || realpathSync.native(exe)!==exe || !(s.mode&0o100) || (s.mode&0o022)) throw Error('Solver build did not produce a private regular executable');
    const v=await run([...clean,exe,'--version'],{cwd:dir,signal:rt.signal,timeoutMs:60_000}), version=v.stdout.trim();
    if (v.code!==0 || !/^Z3 version \d+\.\d+\.\d+ /.test(version)) throw Error(`Unexpected solver version: ${version.slice(0,200)}`);
    const solver={exe,version,sha256:createHash('sha256').update(readFileSync(exe)).digest('hex'),source};
    saveEvidence(join(dir,'solver.json'),JSON.stringify(solver)+'\n',true);
    const dirty=await run(['/usr/bin/git','-C',p.worktree,'status','--porcelain','--untracked-files=all'],{cwd:dir,signal:rt.signal});
    if (dirty.code!==0 || dirty.stdout.trim()) throw Error(`Solver build changed the private worktree: ${dirty.stdout.slice(0,400)}`);
    return solver;
  },rt.trace);
}

/** A solver artifact is not a Pulse acceptance, checker edit or promotion permit. */
export async function produceCertificates(rt:CampaignRuntime, ordinal:number):Promise<Proofs> {
  rt.signal.throwIfAborted();
  if (!Number.isSafeInteger(ordinal) || ordinal<0) throw Error('Invalid certificate ordinal');
  const p=rt.paths, base=join(p.state,'certificates'), round=join(base,String(ordinal));
  const exe=rt.solver;
  if (!exe) throw Error('Solver not built');
  privateDir(p.state);
  if (!existsSync(base)) mkdirSync(base,{mode:0o700});
  privateDir(base);
  const markers=readdirSync(base).filter(n=>/^session-[a-f0-9]{64}$/.test(n));
  if (!markers.length && !ordinal && readdirSync(base).length===0) {
    const marker=`session-${randomBytes(32).toString('hex')}`;
    mkdirSync(join(base,marker),{mode:0o700}); markers.push(marker);
  }
  if (markers.length!==1) throw Error('Missing or ambiguous certificate session');
  privateDir(join(base,markers[0]!));
  const session=markers[0]!.slice(8);
  const newest=Math.max(-1,...readdirSync(base).filter(n=>/^(?:0|[1-9]\d*)$/.test(n)).map(Number));
  if (newest!==ordinal-1 && newest!==ordinal) throw Error('Out-of-sequence certificate ordinal');
  const receipt=(n:number)=>{
    const path=join(base,String(n)); privateDir(path);
    const r=json(join(path,'receipt.json'));
    if (r.ordinal!==n || r.seed!==`certificate:${session}:${n}` || r.cohort!==rotation[n%keep]) throw Error('Certificate ledger mismatch');
    return r;
  };
  if (ordinal) receipt(ordinal-1);
  if (!existsSync(round)) mkdirSync(round,{mode:0o700}); privateDir(round);
  const work=join(round,'work');
  const seed=`certificate:${session}:${ordinal}`, cohort=rotation[ordinal%keep]!;
  const finish=()=>{
    const report=receipt(ordinal) as Certificates;
    if (report.proved && !existsSync(join(base,'example'))) {
      privateDir(join(work,'example')); renameSync(join(work,'example'),join(base,'example'));
    }
    const expired=join(base,String(ordinal-keep));
    if (ordinal>=keep && existsSync(expired)) {
      privateDir(expired); rmSync(expired,{recursive:true});
    }
    return {...report,examples:examples(work)};
  };
  if (existsSync(join(round,'receipt.json'))) return finish();
  // The graph owns this slot exclusively. Nothing inside work is admitted until the outer receipt exists.
  if (existsSync(work)) { privateDir(work); rmSync(work,{recursive:true}); }
  mkdirSync(work,{mode:0o700});
  const assets=join(dirname(p.repo),'pulse-discovery-assets'), py=join(assets,'venv','bin','python');
  privateDir(assets);
  if(realpathSync.native(py)!=='/usr/bin/python3.12') throw Error('Unexpected certificate cohort interpreter');
  const driver=join(import.meta.dir,'continuous-certificates.py'), tool=join(import.meta.dir,'cohorts.py');
  return withCollectionRunner(undefined,rt.recorder,p.worktree,async run=>{
    const invoke=async (args:string[],timeoutMs:number)=>{
      const r=await run([...clean,...args],{cwd:work,signal:rt.signal,timeoutMs});
      rt.signal.throwIfAborted();
      if (r.code!==0) throw Error(`Certificate ${cohort}: ${args[4]} exit ${r.code}: ${(r.stderr || r.stdout).slice(-2000)}`);
      return r.stdout;
    };
    const select=['--assets',assets,'--repo',p.repo,'--z3test',p.corpus,'--round',work,'--cohort',cohort,'--seed',seed];
    await invoke([py,'-I','-B','-S',tool,'prepare',...select],60*60_000);
    const selection=digest(await invoke([py,'-I','-B','-S',tool,'verify-selection',...select],60*60_000));
    if (selection!==digest(evidenceBytes(join(work,'selection.json')))) throw Error('Verified selection bytes changed');
    await invoke(['/usr/bin/python3.12','-I','-B','-S',driver,exe,String(ordinal),cohort,seed,selection],65*60_000);
    const report=json(join(work,'receipt.json')) as Certificates;
    if (report.ordinal!==ordinal || report.seed!==seed || report.cohort!==cohort || report.selectionSha256!==selection || report.caseLedgerSha256!==digest(evidenceBytes(join(work,'cases.jsonl'))) || !Number.isSafeInteger(report.proved) || report.proved<0 || !Number.isSafeInteger(report.attempted) || report.attempted<0) throw Error('Invalid certificate receipt');
    saveEvidence(join(round,'receipt.json'),JSON.stringify({...report,ledger:'work/cases.jsonl',artifactRoot:'work'})+'\n',true);
    return finish();
  },rt.trace);
}
