import { availableParallelism } from 'node:os';
import { randomUUID } from 'node:crypto';
import { lstatSync, mkdirSync, realpathSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import { evaluationPaths, must, parseDiagnostic, prCandidateFailure, type Analysis, type Run } from './evaluation.ts';
import { withCollectionRunner } from './collection-runner.ts';
import { check, digest, oid, type Parent } from './publication.ts';
import { evidenceBytes, ownedDirectory, saveEvidence, type Paths } from './state.ts';

export const rotation = ['qfff','smtlib-sample','smtlib-extended','qfbv','fstar-build','proofs'] as const;
export type Cohort = typeof rotation[number];
const limits = {
  qfff: [25,600,4096], 'smtlib-sample': [225,3600,4096], 'smtlib-extended': [285,3600,4096],
  qfbv: [300,1800,4096], 'fstar-build': [583,1800,2048], proofs: [17,1800,2048],
} as const;
const hex = /^[a-f0-9]{64}$/;
const json = (path: string) => JSON.parse(evidenceBytes(path).toString('utf8'));
const present = (path: string) => lstatSync(path,{throwIfNoEntry:false}) !== undefined;
export const seal = (path: string, value: unknown) => saveEvidence(path,JSON.stringify(value)+'\n',true);
const hashFile = (path: string) => digest(evidenceBytes(path));
function sameSeal(path: string, value: unknown) {
  if (present(path)) check(isDeepStrictEqual(json(path),value),`Discovery seal changed: ${path}`);
  else seal(path,value);
}
function privateDir(dir: string) {
  check((ownedDirectory(dir,true).mode & 0o077) === 0,`Discovery directory is not private: ${dir}`);
}
export function roundSlot(bindingSeed: string, ordinal: number) {
  oid(bindingSeed);
  check(Number.isSafeInteger(ordinal) && ordinal >= 0,'Invalid discovery ordinal');
  return {ordinal,cohort:rotation[ordinal % rotation.length]!,seed:`pulse:${bindingSeed}:${ordinal}`};
}
export type DiscoveryHeader = Parent & ReturnType<typeof roundSlot> & {iteration:number; tree:string; evaluator:string; discoveryVersion:string};
export type Selection = {cohort:Cohort; seed:string; root:string; corpusPath:string; corpusCommit:string; manifest:string|null; manifestSha256:string|null; cases:{path:string;sha256:string}[]; identity:unknown};
export type Frozen = {dir:string; header:DiscoveryHeader; selection:Selection; selectionHash:string};
export type FamilyObservation = {rule:string; shape:string; count:number; firstIndex:number; representative:string|null};
export type QueryObservation = {path:string;inputSha256:string;checkIndex:number;unsatOrdinal:number|null;verdict:string;pending:number|null;familiesComplete:boolean;families:FamilyObservation[];eligible:boolean;stage?:string;representative?:string;evidence?:{code:number;stdout:string;stderr:string};raw?:string;reason?:string;diagnosticInvalid?:boolean};
export type Observation = {complete:boolean;attempted:number;counts:Record<string,number>;rows:{path:string;outcome:string;verdict:string}[];queries:QueryObservation[];queryCounts:Record<string,number>;artifacts:Record<string,string>;sourceSha:string;checkerSha256:string};
export type Witness = {id:string;cohort:Cohort;path:string;inputSha256:string;checkIndex:number;unsatOrdinal:number;ruleOrStage:string;shapeOrRepresentative:string;representative:string;verdict:string;pending:number;familyCount:number};
export type OfferHistory = {offered:number;attempts:number;exhausted:boolean};
export type RoundVerdict = {iteration:number;ordinal:number|null;outcome:'published'|'exhausted'|'deferred'|'empty'|'obsolete';targetId:string|null;head:string};
export class DiscoveryUnavailable extends Error {}

const cohorts = join(import.meta.dir,'cohorts.py'), observer = join(import.meta.dir,'discovery-observe.py');
function python(assets:string) {
  privateDir(assets);
  const exe=join(assets,'venv','bin','python');
  check(realpathSync.native(exe)==='/usr/bin/python3.12','Discovery requires the provisioned Python 3.12 venv');
  return [exe,'-I','-B','-S']; // Never execute site import hooks before verifying the wheel.
}
const isolated = (cmd:string[], env:Record<string,string>={}) => ['/usr/bin/env','-i','PATH=/usr/bin:/bin','HOME=/nonexistent','LC_ALL=C','GIT_CONFIG_NOSYSTEM=1','GIT_CONFIG_GLOBAL=/dev/null','GIT_NO_REPLACE_OBJECTS=1','GIT_TERMINAL_PROMPT=0',...Object.entries(env).map(([k,v])=>`${k}=${v}`),...cmd];
const assetsOf = (p:Paths) => join(dirname(p.repo),'pulse-discovery-assets');
async function inputTool(p:Paths, run:Run, signal:AbortSignal|undefined, command:string, args:string[] = []) {
  const assets=assetsOf(p);
  const r=await run(isolated([...python(assets),cohorts,command,'--assets',assets,'--repo',p.repo,'--z3test',p.corpus,...args]),{cwd:p.state,signal});
  signal?.throwIfAborted();
  if (r.code===75) throw new DiscoveryUnavailable(`${command}: ${(r.stderr || r.stdout).slice(-1600)}`);
  check(r.code===0,`Discovery ${command} failed (${r.code}): ${(r.stderr || r.stdout).slice(-1600)}`);
  return r.stdout;
}
export function versionFrom(identity:unknown) {
  const policy=['evaluation.ts','recovery-verify.ts','recovery-tools.ts','rule-edit.ts','target.ts','target-attempt.ts','target-gate.ts','target-verify.ts','continuous-target.ts'];
  return digest(JSON.stringify([identity,...[import.meta.path,observer,...policy.map(n=>join(import.meta.dir,n))].map(hashFile)]));
}
export async function discoveryVersion(p:Paths,run:Run,signal?:AbortSignal) {
  return versionFrom(JSON.parse(await inputTool(p,run,signal,'identity')));
}
function selectionArgs(dir:string, header:DiscoveryHeader) { return ['--round',dir,'--cohort',header.cohort,'--seed',header.seed]; }
function selected(dir:string,header:DiscoveryHeader) {
  const path=join(dir,'selection.json'), selection:Selection=json(path), selectionHash=hashFile(path);
  check(versionFrom(selection.identity)===header.discoveryVersion && selection.cohort===header.cohort && selection.seed===header.seed && selection.cases.length===limits[header.cohort][0] &&
    new Set(selection.cases.map(c=>c.path)).size===selection.cases.length && selection.cases.every(c=>hex.test(c.sha256)), 'Discovery input membership mismatch');
  return {dir,header,selection,selectionHash};
}
export async function freezeDiscovery(p:Paths, parent:Parent, iteration:number, bindingSeed:string, ordinal:number, before:Analysis, run:Run, signal?:AbortSignal):Promise<Frozen> {
  check(prCandidateFailure(before)===null && before.sha===parent.P && hex.test(before.evaluator) && Number.isSafeInteger(iteration) && iteration>0,'Discovery requires authenticated green control');
  for(const id of [parent.H,parent.M,parent.P,before.tree]) oid(id);
  const refs=(await must(['/usr/bin/git','--no-optional-locks','rev-parse',`refs/pulse/parents/${parent.H}/${parent.M}`,`${parent.P}^{tree}`],{cwd:p.repo,signal})).trimEnd().split('\n');
  check(isDeepStrictEqual(refs,[parent.P,before.tree]) && before.evidenceSha256 && hex.test(before.evidenceSha256),'Discovery control is not the bound clean parent tree');
  const root=join(p.state,'runs',String(iteration)); privateDir(root);
  const dir=join(root,'discovery'); if (!present(dir)) mkdirSync(dir,{mode:0o700}); privateDir(dir);
  const {H,M,P}=parent;
  const header:DiscoveryHeader={iteration,...roundSlot(bindingSeed,ordinal),H,M,P,tree:before.tree,evaluator:before.evaluator,discoveryVersion:await discoveryVersion(p,run,signal)};
  sameSeal(join(dir,'round.json'),header);
  const args=selectionArgs(dir,header);
  if (!present(join(dir,'selection.json'))) await inputTool(p,run,signal,'prepare',args);
  await inputTool(p,run,signal,'verify-selection',args);
  const f=selected(dir,header); sameSeal(join(dir,'selection.seal.json'),{round:hashFile(join(dir,'round.json')),selection:f.selectionHash});
  return f;
}
async function verifyFrozen(p:Paths, f:Frozen, run:Run, signal?:AbortSignal) {
  check(f.dir===join(p.state,'runs',String(f.header.iteration),'discovery') && isDeepStrictEqual(json(join(f.dir,'round.json')),f.header) &&
    isDeepStrictEqual(json(join(f.dir,'selection.seal.json')),{round:hashFile(join(f.dir,'round.json')),selection:f.selectionHash}) &&
    hashFile(join(f.dir,'selection.json'))===f.selectionHash && isDeepStrictEqual(f.selection,json(join(f.dir,'selection.json'))) &&
    versionFrom(f.selection.identity)===f.header.discoveryVersion,'Frozen discovery authority changed');
  await inputTool(p,run,signal,'verify-selection',selectionArgs(f.dir,f.header));
}
export function runArgs(s:Selection,checker:string,report:string) {
  const [count,total,memory]=limits[s.cohort];
  return ['run','--checker',checker,'--corpus',s.root,'--corpus-path',s.corpusPath,'--corpus-commit',s.corpusCommit,'--expected-cases',String(count),'--max-cases','0','--solver-timeout-ms','10000','--case-timeout-seconds','60','--total-timeout-seconds',String(total),'--memory-limit-mb',String(memory),'--output',report,...(s.manifest?['--manifest',s.manifest]:[]),...(s.cohort==='fstar-build'?['--interactive','--readable']:[])];
}
function buildIdentity(p:Paths, out:string, a:Analysis) {
  check(p.reviewedUpstream && a.evidenceSha256 && hashFile(join(out,'evidence.json'))===a.evidenceSha256 && prCandidateFailure(a)===null,'Discovery checker lacks complete control evidence');
  const checker=evaluationPaths(p,out).checker, inv=json(join(out,'evidence.json')), build=json(join(out,'build.json'));
  check(inv['build.json']===hashFile(join(out,'build.json')) && build.tree===a.tree && build.sha===a.sha && build.evaluator===a.evaluator && build.exit_code===0 &&
    build.checker_sha256===inv['checker/checker'] && build.checker_sha256===hashFile(checker),'Wrong built discovery checker');
  return {checker,sourceSha:oid(build.source_sha),checkerSha256:build.checker_sha256 as string};
}
async function observe(p:Paths,f:Frozen,out:string,control:Analysis,dest:string,run:Run,signal?:AbortSignal) {
  const {checker,sourceSha,checkerSha256}=buildIdentity(p,out,control), report=join(dest,'report'), assets=assetsOf(p);
  const r=await run(isolated([...python(assets),observer,'--assets',assets,'--selection',join(f.dir,'selection.json'),'--report',report,'--checker',checker,'--source-sha',sourceSha]),{cwd:dest,signal});
  signal?.throwIfAborted(); check(r.code===0,`Discovery observation failed (${r.code}): ${(r.stderr || r.stdout).slice(-1600)}`);
  const o:Observation=JSON.parse(r.stdout);
  check(o.complete && o.attempted===f.selection.cases.length && o.rows.length===o.attempted && o.checkerSha256===checkerSha256 && o.sourceSha===sourceSha,'Incomplete discovery measurement');
  for (const q of o.queries) if (q.eligible && f.header.cohort!=='fstar-build') {
    check(q.evidence,'Missing batch replay');
    const d=parseDiagnostic(q.verdict,q.evidence);
    check(q.verdict==='REJECT' ? d.stage?.split(' ').includes(`stage=${q.stage}`) : d.families.every(([rule,shape,count,first])=>q.families.some(v=>v.rule===rule && v.shape===shape && v.count===count && String(v.firstIndex)===first)) && d.families.length===q.families.length,'Discovery obligation disagrees with scored replay');
  }
  const exits=json(join(report,'exits.json'));
  const logs={'run.log':hashFile(join(dest,'run.log')),...(exits.diagnose!==null && {'diagnose.log':hashFile(join(dest,'diagnose.log'))})};
  return {...o,logs,selectionHash:f.selectionHash,tree:control.tree,evaluator:control.evaluator,control:control.evidenceSha256,discoveryVersion:f.header.discoveryVersion};
}
/** Caller supplies the graph-owned collection, never a checker path or executable from an agent. */
export async function measureDiscovery(p:Paths,f:Frozen,out:string,control:Analysis,dest:string,collection:Parameters<typeof withCollectionRunner>[0],recorder:Parameters<typeof withCollectionRunner>[1],signal?:AbortSignal,trace?:Parameters<typeof withCollectionRunner>[4]) {
  return withCollectionRunner(collection,recorder,p.worktree,async run=>{
    await verifyFrozen(p,f,run,signal); privateDir(dirname(dest));
    mkdirSync(dest,{mode:0o700}); const report=join(dest,'report'); mkdirSync(report,{mode:0o700});
    const {checker,sourceSha}=buildIdentity(p,out,control), assets=assetsOf(p), s=f.selection;
    const command=(args:string[])=>isolated([...python(assets),join(assets,'bench','scripts','run_pulse_checker_parallel.py'),...args],{SOURCE_SHA:sourceSha,PULSE_CHECKER_TOOLS:join(assets,'tools'),PULSE_CHECKER_JOBS:String(Math.min(64,availableParallelism()))});
    const scored=await run(command(runArgs(s,checker,report)),{cwd:dest,log:join(dest,'run.log'),signal});
    signal?.throwIfAborted(); check(scored.code===0||scored.code===1,`Interrupted discovery run: ${scored.code}`);
    let diagnose:number|null=null;
    if (s.cohort!=='fstar-build') {
      const paths=new Set(s.cases.map(c=>c.path));
      const rows=evidenceBytes(join(report,'results.jsonl')).toString('utf8').trimEnd().split('\n').map(l=>JSON.parse(l));
      check(rows.length===paths.size && rows.every(r=>paths.delete(r.path)) && paths.size===0,'Unauthenticated diagnostic replay membership');
      if (rows.some(r=>r.outcome==='PARTIAL'||r.outcome==='REJECT')) {
        diagnose=(await run(command(['diagnose','--readable','--checker',checker,'--corpus',s.root,'--output',report,'--total-timeout-seconds','900']),{cwd:dest,log:join(dest,'diagnose.log'),signal})).code;
        signal?.throwIfAborted(); check(diagnose===0||diagnose===1,`Interrupted diagnostic replay: ${diagnose}`);
      }
    }
    seal(join(report,'exits.json'),{run:scored.code,diagnose});
    await verifyFrozen(p,f,run,signal);
    const o=await observe(p,f,out,control,dest,run,signal); seal(join(dest,'inventory.json'),o); return o;
  },trace);
}
export async function reopenDiscovery(p:Paths,f:Frozen,out:string,control:Analysis,dest:string,run:Run,signal?:AbortSignal) {
  await verifyFrozen(p,f,run,signal);
  const o=await observe(p,f,out,control,dest,run,signal);
  check(isDeepStrictEqual(o,json(join(dest,'inventory.json'))),'Retained discovery inventory changed'); return o;
}
export function beforeScan(f:Frozen) {
  const m=json(join(f.dir,'scan.json'));
  check(typeof m.name==='string' && /^scan-[a-f0-9-]{36}$/.test(m.name) && m.selectionHash===f.selectionHash,'Wrong retained discovery scan');
  const dir=join(f.dir,m.name);
  check(hashFile(join(dir,'inventory.json'))===m.inventoryHash,'Discovery scan inventory changed'); return dir;
}
export async function scanDiscovery(p:Paths,f:Frozen,out:string,a:Analysis,collection:Parameters<typeof withCollectionRunner>[0],recorder:Parameters<typeof withCollectionRunner>[1],signal?:AbortSignal,trace?:Parameters<typeof withCollectionRunner>[4]) {
  check(a.tree===f.header.tree && a.sha===f.header.P && a.evaluator===f.header.evaluator,'Discovery scan is not the captured green parent');
  const marker=join(f.dir,'scan.json');
  if(present(marker)) {
    const dir=beforeScan(f);
    return {dir,inventory:await withCollectionRunner(collection,recorder,p.worktree,run=>reopenDiscovery(p,f,out,a,dir,run,signal),trace)};
  }
  const name=`scan-${randomUUID()}`,dir=join(f.dir,name);
  const inventory=await measureDiscovery(p,f,out,a,dir,collection,recorder,signal,trace);
  seal(marker,{name,inventoryHash:hashFile(join(dir,'inventory.json')),selectionHash:f.selectionHash}); return {dir,inventory};
}
export function observedWitnesses(cohort:Cohort,inventory:Observation) {
  const found=new Map<string,Witness>();
  for (const q of inventory.queries) {
    if (!q.eligible || !q.unsatOrdinal) continue;
    const add=(rule:string,shape:string,rep:string,count:number)=>{
      const id=digest(JSON.stringify([cohort,q.inputSha256,q.checkIndex,q.unsatOrdinal,rule,shape]));
      if (!found.has(id)) found.set(id,{id,cohort,path:q.path,inputSha256:q.inputSha256,checkIndex:q.checkIndex,unsatOrdinal:q.unsatOrdinal!,ruleOrStage:rule,shapeOrRepresentative:shape,representative:rep,verdict:q.verdict,pending:q.pending??0,familyCount:count});
    };
    if (q.verdict==='REJECT' && q.stage && q.representative) add(q.stage,q.representative,q.representative,1);
    else if (/^PARTIAL [1-9]\d*$/.test(q.verdict)) for (const f of q.families) if (f.representative) add(f.rule,f.shape,f.representative,f.count);
  }
  return found;
}
export function witnessPage(cohort:Cohort,inventory:Observation,history:ReadonlyMap<string,OfferHistory>) {
  const sorted=[...observedWitnesses(cohort,inventory).values()].filter(w=>!history.get(w.id)?.exhausted).sort((a,b)=>(history.get(a.id)?.offered??0)-(history.get(b.id)?.offered??0) || (history.get(a.id)?.attempts??0)-(history.get(b.id)?.attempts??0) || b.pending-a.pending || (a.id<b.id?-1:1));
  return {eligible:sorted.length,offered:sorted.slice(0,16)};
}
