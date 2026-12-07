import { createHash } from 'node:crypto';
import { closeSync, constants, fsyncSync, lstatSync, mkdirSync, openSync, readdirSync } from 'node:fs';
import { open } from 'node:fs/promises';
import { dirname, join, relative } from 'node:path';
import { isDeepStrictEqual as same } from 'node:util';
import { versionFrom } from './discovery.ts';
import { must } from './evaluation.ts';
import { branchName, check, digest, oid, type Parent } from './publication.ts';
import { proofWorkspace } from './recovery-tools.ts';
import { CandidateRejection, prepareProofCheckout, seedProofFiles, stageProofCheckout, type ProofFiles } from './recovery-verify.ts';
import { current, evidenceBytes, isPrivateCampaign, ownedDirectory, saveEvidence, StateConflict, type Paths } from './state.ts';
import type { Offer } from './target.ts';

export type TargetBinding = Readonly<Parent & {iteration:number;taskId:string;evaluator:string;discoveryVersion:string;targetId:string;hook:string;offerHash:string;selectionHash:string}>;
export type TargetAttempt = Readonly<{binding:TargetBinding;k:number;dir:string;workspace:string;cache?:string}>;
export type TargetDecision = {status:'verified'|'rejected'|'exhausted';policyValid:boolean;reason:string;diagnostic?:string;report:unknown};
type Capture = {requestHash:string;parent:string;tree:string;patchHash:string;files:ProofFiles};
export type TargetResult = Omit<TargetDecision,'diagnostic'> & Capture & {k:number;diagnostic:string;authorReportHash:string;afterOut:string|null;artifacts:Record<string,string>;cacheHash:string|null};
const cap=5, sha=/^[a-f0-9]{64}$/, modulePath=/^fstar\/Z3[A-Za-z0-9_]+\.fst$/;
const exists=(p:string)=>lstatSync(p,{throwIfNoEntry:false})!==undefined;
function record(bytes:Buffer|string) {
  try {const v=JSON.parse(bytes.toString());check(v && typeof v==='object' && !Array.isArray(v),'Expected an evidence object');return v;}
  catch(cause){throw new StateConflict('Malformed target evidence',{cause});}
}
const json=(p:string)=>record(evidenceBytes(p));
const put=(p:string,value:unknown)=>saveEvidence(p,JSON.stringify(value)+'\n',true);
function sealed(path:string) {
  check(exists(path),`Missing sealed target evidence: ${path}`);
  check((lstatSync(path).mode & 0o777)===0o400,`Not sealed host evidence: ${path}`);
  return evidenceBytes(path);
}
const sealedJson=(path:string)=>record(sealed(path));
const priv=(dir:string)=>check((ownedDirectory(dir,true).mode & 0o077)===0,`Expected private directory: ${dir}`);
const git=(cwd:string,signal:AbortSignal,...args:string[])=>must(['/usr/bin/git','--no-optional-locks','-c','core.hooksPath=/dev/null','-c','core.fsmonitor=false',...args],{cwd,signal});
const root=(p:Paths,b:TargetBinding)=>join(p.state,'runs',String(b.iteration));
function makePrivateDirectory(dir:string) {
  mkdirSync(dir,{mode:0o700});
  const fd=openSync(dirname(dir),constants.O_RDONLY|constants.O_DIRECTORY|constants.O_NOFOLLOW);
  try {fsyncSync(fd);} finally {closeSync(fd);}
}
function authority(p:Paths,b:TargetBinding) {
  check(Number.isSafeInteger(b.iteration) && b.iteration>0 && current(p)===b.iteration && p.reviewedUpstream===b.M &&
    typeof b.taskId==='string' && b.taskId.trim().length>0 && b.taskId.length<=256 && /^Z3\w+\.[a-z][\w']*$/.test(b.hook) &&
    [b.evaluator,b.discoveryVersion,b.targetId,b.offerHash,b.selectionHash].every(s=>typeof s==='string' && sha.test(s)), 'Unbound target attempt');
  for(const id of [b.H,b.M,b.P])oid(id);
  check(json(join(p.state,'.pulse-local.json')).tip===b.P,'Stale target parent');
  if(isPrivateCampaign(p)) {
    check(!exists(join(p.repo,'.git','pulse-binding.json')),'Private target cannot use a publisher binding');
  } else {
    const pub=json(join(p.repo,'.git','pulse-binding.json'));
    check(pub.pr===null && pub.branch===branchName && pub.head===b.H && pub.iteration<b.iteration,'Stale target parent or fork binding');
  }
  const round=root(p,b);priv(round);
  check(!readdirSync(round).some(n=>['result.json','publication','basis.json','attempt.patch','round-verdict.json'].includes(n) || n.startsWith('.result.') || n.startsWith('.pulse-write-')), 'Target round already decided or has ambiguous publication effects');
}
async function context(p:Paths,b:TargetBinding,signal:AbortSignal) {
  signal.throwIfAborted();authority(p,b);
  const d=join(root(p,b),'discovery');priv(d);
  const header=json(join(d,'round.json')),selection=json(join(d,'selection.seal.json')),offerBytes=sealed(join(d,'offer.json')),offer:Offer=record(offerBytes),assignmentBytes=sealed(join(d,'assignment.json')), assignment=record(assignmentBytes),scan=json(join(d,'scan.json'));
  const selectionBytes=evidenceBytes(join(d,'selection.json'));
  check(['H','M','P','iteration','evaluator','discoveryVersion'].every(k=>header[k]===b[k as keyof TargetBinding]) &&
    offer.iteration===b.iteration && offer.ordinal===header.ordinal && offer.tree===header.tree && offer.evaluator===b.evaluator && offer.discoveryVersion===b.discoveryVersion &&
    same(selection,{round:digest(evidenceBytes(join(d,'round.json'))),selection:b.selectionHash}) && offer.selectionHash===b.selectionHash && digest(selectionBytes)===b.selectionHash &&
    versionFrom(record(selectionBytes).identity)===b.discoveryVersion && digest(offerBytes)===b.offerHash,'Changed discovery policy, round, offer or selection');
  check(/^scan-[a-f0-9-]{36}$/.test(scan.name) && scan.selectionHash===b.selectionHash && scan.inventoryHash===offer.beforeHash &&
    digest(sealed(join(d,scan.name,'inventory.json')))===offer.beforeHash && assignment.returnHash===digest(sealed(join(d,'generator-return.json'))),'Changed generator settlement or original discovery inventory');
  check(Array.isArray(offer.hooks) && Array.isArray(offer.offered),'Malformed sealed target offer');
  const hooks=offer.hooks.filter(h=>h.hook===b.hook);
  check(offer.offered.filter(w=>w.id===b.targetId).length===1 && hooks.length===1 && hooks[0]!.module===`fstar/${b.hook.split('.')[0]}.fst` &&
    assignment.offerHash===b.offerHash && assignment.proposal?.iteration===b.iteration && assignment.proposal.id===b.targetId && assignment.proposal.hook===b.hook && assignment.task?.taskId===b.taskId,'Stale or fabricated target assignment');
  const editable=[hooks[0]!.module,...hooks[0]!.tests].sort();
  check(editable.every(f=>modulePath.test(f)) && new Set(editable).size===editable.length,'Invalid offered edit inventory');
  const [retained,head,dirty,manifest]=await Promise.all([git(p.repo,signal,'rev-parse',`refs/pulse/parents/${b.H}/${b.M}`,`${b.P}^{tree}`,'HEAD'),git(p.worktree,signal,'rev-parse','HEAD'),git(p.worktree,signal,'status','--porcelain','--untracked-files=all'),git(p.repo,signal,'cat-file','blob',`${b.P}:fstar/tools/checker_modules.json`)]);
  const {modules,tests}=record(manifest);
  check(modules.includes(hooks[0]!.module.slice(6)) && hooks[0]!.tests.every(f=>tests.includes(f.slice(6))),'Offer outside registered module and tests');
  check(retained.trimEnd()===`${b.P}\n${header.tree}\n${b.P}` && head.trimEnd()===b.P && !dirty,'Target parent checkout or retained ref changed');
  return {editable,assignmentHash:digest(assignmentBytes)};
}

// A single exclusive result is its own checksummed commit; a later admission binds the previous one.
const attemptEntries=['request.json','prepared.json','candidate','capture.json','author-report.txt','attempt.patch','after','discovery-after','prior-witnesses','result.json'];
function ledger(p:Paths,b:TargetBinding,c:{editable:string[];assignmentHash:string}) {
  const attempts=join(root(p,b),'attempts'), history:TargetResult[]=[];
  let count=0,previous:string|null=null,seed:TargetResult|null=null,last:TargetResult|null=null;
  if(exists(attempts)) {
    priv(attempts);const dirs=readdirSync(attempts).sort((a,z)=>Number(a)-Number(z));
    for(const n of dirs){
      check(n===String(++count) && count<=cap && (!last || last.status==='rejected'),'Unexpected or post-terminal target admission');
      const dir=join(attempts,n);priv(dir);
      check(readdirSync(dir).every(name=>attemptEntries.includes(name)),'Unreconciled integrity conflict or unknown attempt evidence');
      const raw=sealed(join(dir,'request.json')), requestHash=digest(raw);
      check(same(record(raw),{kind:'regression-target',k:count,binding:b,...c,previous,seed:seed?.k??null}),'Changed attempt request, seed or predecessor');
      let resultHash:string|null=null;
      if(exists(join(dir,'result.json'))){
        const bytes=sealed(join(dir,'result.json'));resultHash=digest(bytes);
        const {checksum,...value}=record(bytes), r=value as TargetResult;
        check(checksum===digest(JSON.stringify(value)) && ['verified','rejected','exhausted'].includes(r.status) && r.requestHash===requestHash && r.k===count && r.parent===b.P &&
          typeof r.policyValid==='boolean' && (r.status!=='verified' || r.policyValid) && /^[a-f0-9]{40}$/.test(r.tree) && typeof r.reason==='string' && r.reason.trim() &&
          (!r.policyValid || r.afterOut===join(dir,'after') && Object.keys(r.files).every(f=>c.editable.includes(f))) &&
          Object.entries(r.files).every(([f,v])=>modulePath.test(f) && sha.test(v.originalSha256) && sha.test(v.candidateSha256)) &&
          r.authorReportHash===digest(sealed(join(dir,'author-report.txt'))) && r.patchHash===digest(sealed(join(dir,'attempt.patch'))) &&
          same(sealedJson(join(dir,'capture.json')),{requestHash,parent:b.P,tree:r.tree,patchHash:r.patchHash,files:r.files}), 'Changed sealed target attempt or patch');
        if(r.policyValid && r.status==='rejected')seed=r;
        last=r;history.push(r);
      }
      previous=digest(JSON.stringify([requestHash,resultHash]));
    }
  }
  const status=last?.status==='verified'?'verified':last?.status==='exhausted'||count===cap?'exhausted':'open';
  return {count,status,last,history,seed,previous} as const;
}
export async function targetLedger(p:Paths,b:TargetBinding,signal:AbortSignal) {
  const {count,status,last,history}=ledger(p,b,await context(p,b,signal));
  if(last)await recheck(join(root(p,b),'attempts',String(last.k)),b,last,signal);
  return {count,status,last,history};
}

async function hashFile(path:string,signal:AbortSignal) {
  signal.throwIfAborted();ownedDirectory(dirname(path),true);
  const fd=await open(path,constants.O_RDONLY|constants.O_NOFOLLOW|constants.O_NONBLOCK);
  try {
    const st=await fd.stat();check(st.isFile() && st.uid===process.getuid!() && st.nlink===1,`Unsafe attempt evidence: ${path}`);
    const h=createHash('sha256');for await(const chunk of fd.createReadStream({signal}))h.update(chunk);return h.digest('hex');
  } finally {await fd.close();}
}
async function evidence(dir:string,b:TargetBinding,c:Capture,signal:AbortSignal) {
  const artifacts:Record<string,string>={},out=join(dir,'after');let cacheHash:string|null=null;
  const add=async (name:string)=>{artifacts[name]=await hashFile(join(dir,name),signal);};
  async function walk(path:string) {
    ownedDirectory(path,true);
    for(const n of readdirSync(path,{withFileTypes:true}).sort((a,z)=>a.name.localeCompare(z.name))) {
      const child=join(path,n.name);
      if(n.isDirectory())await walk(child);else await add(relative(dir,child));
    }
  }
  if(exists(out)){
    priv(out);
    for(const n of ['build.log','build.json','evaluator.json','scope-ocaml.json','diagnostics.json','evidence.json'])if(exists(join(out,n)))await add(`after/${n}`);
    if(exists(join(out,'build.json'))){
      const build=json(join(out,'build.json'));
      check(build.sha===b.P && build.tree===c.tree && build.evaluator===b.evaluator && build.build_log_sha256===artifacts['after/build.log'] &&
        Number.isSafeInteger(build.exit_code) && build.exit_code>=0 && build.exit_code<128,'Unbound target build or diagnostic log');
      if(exists(join(out,'evidence.json'))){
        const inv=json(join(out,'evidence.json'));
        for(const [name,hash] of Object.entries(inv)){
          check(name.split('/').every(n=>n.length && n!=='.' && n!=='..') && typeof hash==='string' && sha.test(hash),'Invalid native evidence inventory');
          const rel=`after/${name}`;if(!Object.hasOwn(artifacts,rel))await add(rel);
          check(artifacts[rel]===hash,'Changed native evidence');
        }
      }
      const cache=join(out,'fstar-cache');
      if(exists(cache)){
        ownedDirectory(cache,true);const names=readdirSync(cache).sort();
        // This directory becomes an F* --include path. Never carry source, links or unchecked modules.
        check(names.every(n=>/^[\w.]+\.fsti?\.checked$/.test(n)),'Non-checked file in F* cache');
        const hashes=[];for(const n of names){const rel=`after/fstar-cache/${n}`;if(!Object.hasOwn(artifacts,rel))await add(rel);hashes.push([n,artifacts[rel]]);}
        if(names.length)cacheHash=digest(JSON.stringify(hashes));
      }
    }
  }
  for(const name of ['discovery-after','prior-witnesses'])if(exists(join(dir,name)))await walk(join(dir,name));
  return {artifacts,cacheHash,afterOut:exists(out)?out:null};
}
async function recheck(dir:string,b:TargetBinding,r:TargetResult,signal:AbortSignal) {
  const v=await evidence(dir,b,r,signal);
  check(v.cacheHash===r.cacheHash && v.afterOut===r.afterOut && same(v.artifacts,r.artifacts),'Sealed target reports, build or cache changed');
}

type Live = {p:Paths;c:{editable:string[];assignmentHash:string};signal:AbortSignal;abort:()=>void;phase:'reserved'|'author'|'revoked'|'capturing'|'captured'|'finishing';capture?:Capture;authorReportHash?:string};
const handles=new WeakMap<TargetAttempt,Live>(), active=new Map<string,TargetAttempt>();
function live(a:TargetAttempt) {
  const s=handles.get(a);check(s && active.get(dirname(a.dir))===a,'No live target attempt');s.signal.throwIfAborted();return s;
}
export async function reserveTargetAttempt(p:Paths,binding:TargetBinding,editable:readonly string[],signal:AbortSignal):Promise<TargetAttempt> {
  const b=Object.freeze({...binding}), c=await context(p,b,signal), l=ledger(p,b,c), attempts=join(root(p,b),'attempts');
  const old=active.get(attempts);
  check(!old || handles.get(old)?.signal.aborted,'Concurrent or unsettled target attempt');
  check(l.status==='open' && same(c.editable,[...editable].sort()),'Target exhausted, verified, or requested edit grant differs from host offer');
  for(const r of new Set([l.last,l.seed]))if(r)await recheck(join(attempts,String(r.k)),b,r,signal);
  signal.throwIfAborted();authority(p,b);
  if(!exists(attempts))makePrivateDirectory(attempts);priv(attempts);
  const k=l.count+1,dir=join(attempts,String(k)),workspace=join(dir,'candidate');makePrivateDirectory(dir);
  put(join(dir,'request.json'),{kind:'regression-target',k,binding:b,...c,previous:l.previous,seed:l.seed?.k??null});
  const prepared=await prepareProofCheckout(p,{...b,dir},signal);
  const ancestor=l.seed ? join(attempts,String(l.seed.k)) : undefined;
  if(ancestor && l.seed)await seedProofFiles(join(ancestor,'candidate'),workspace,l.seed.files,signal);
  put(join(dir,'prepared.json'),prepared);
  const a=Object.freeze({binding:b,k,dir,workspace,...(ancestor && l.seed?.cacheHash ? {cache:join(ancestor,'after','fstar-cache')} : {})});
  const abort=()=>{if(active.get(attempts)===a)active.delete(attempts);};
  signal.throwIfAborted();authority(p,b);handles.set(a,{p,c,signal,abort,phase:'reserved'});active.set(attempts,a);
  signal.addEventListener('abort',abort,{once:true});return a;
}
export async function targetWorkspace(a:TargetAttempt,isActive:()=>boolean,signal:AbortSignal) {
  const s=live(a);check(s.phase==='reserved' && s.signal===signal,'Stale or reused target edit grant');
  s.phase='author';return proofWorkspace(a.workspace,a.binding.P,s.c.editable,()=>{
    if(active.get(dirname(a.dir))!==a || s.phase!=='author' || !isActive())return false;
    authority(s.p,a.binding);return true;
  },signal);
}
export function revokeTargetAttempt(a:TargetAttempt) {
  // Revocation also works in a cancelled settlement's finally block.
  const s=handles.get(a);check(s && (s.phase==='author' || s.phase==='revoked'),'Unexpected target revocation');s.phase='revoked';
}
export async function captureTargetAttempt(p:Paths,a:TargetAttempt,signal:AbortSignal,authorReport:string) {
  const s=live(a);check(s.p===p && s.phase==='revoked' && s.signal===signal && typeof authorReport==='string' && authorReport.trim(),'Invalid author settlement or unreleased grant');
  s.phase='capturing';const b=a.binding,c=await context(p,b,signal),l=ledger(p,b,c);
  check(same(c,s.c) && l.count===a.k && (!l.last || l.last.k<a.k),'Target attempt already settled or no longer current');
  check(same(readdirSync(a.dir).sort(),['candidate','prepared.json','request.json']),'Unexpected evidence before target capture');
  saveEvidence(join(a.dir,'author-report.txt'),authorReport,true);s.authorReportHash=digest(authorReport);
  const staged=await stageProofCheckout(p,{...b,dir:a.dir},true,signal).catch(err=>{
    // These edits cannot originate from the granted regular tracked file tools. Do not issue another grant.
    signal.throwIfAborted();
    if(err instanceof CandidateRejection || err instanceof StateConflict){
      put(join(a.dir,'conflict.json'),{reason:err.message});
      throw new StateConflict(`Uncapturable target checkout: ${err.message}`,{cause:err});
    }
    throw err;
  });
  const patch=join(a.dir,'attempt.patch'),patchHash=digest(staged.diff);saveEvidence(patch,staged.diff,true);
  const capture:Capture={requestHash:digest(sealed(join(a.dir,'request.json'))),parent:b.P,tree:staged.tree,patchHash,files:staged.files};
  put(join(a.dir,'capture.json'),capture);s.capture=capture;s.phase='captured';
  const repeated=l.history.find(r=>r.status==='rejected' && (r.patchHash===patchHash || r.tree===staged.tree));
  const outside=Object.keys(capture.files).some(file=>!c.editable.includes(file));
  const reason=/^INFEASIBLE\s*:/i.test(authorReport)?'ProofAuthor reported infeasibility':!staged.changes.length?'No proof files edited':repeated?`Repeated rejected patch or tree from attempt ${repeated.k}`:outside?'Edited a source outside the selected hook':undefined;
  if(reason){
    const status=outside && !/^INFEASIBLE\s*:/i.test(authorReport) && !repeated?'rejected':'exhausted';
    const result=await finishTargetAttempt(p,a,{status,policyValid:false,reason,diagnostic:reason==='ProofAuthor reported infeasibility'?authorReport.slice(0,2000):reason,report:null},signal);
    return {kind:result.status==='rejected'?'rejected' as const:'exhausted' as const,reason:result.reason,result};
  }
  if(a.cache && l.seed)await recheck(join(dirname(a.dir),String(l.seed.k)),b,l.seed,signal);
  return {kind:'candidate' as const,tree:staged.tree,patch,patchHash,changes:staged.changes,files:staged.files};
}
export async function finishTargetAttempt(p:Paths,a:TargetAttempt,decision:TargetDecision,signal:AbortSignal):Promise<TargetResult> {
  const s=live(a);check(s.p===p && s.signal===signal && s.phase==='captured' && s.capture && s.authorReportHash,'Missing live capture or duplicate target settlement');
  s.phase='finishing';const b=a.binding,c=await context(p,b,signal),l=ledger(p,b,c),capture=s.capture;
  check(l.count===a.k && same(c,s.c) && same(capture,sealedJson(join(a.dir,'capture.json'))) && capture.patchHash===digest(sealed(join(a.dir,'attempt.patch'))) && s.authorReportHash===digest(sealed(join(a.dir,'author-report.txt'))),'Target capture changed before settlement');
  check(['verified','rejected','exhausted'].includes(decision.status) && typeof decision.policyValid==='boolean' && decision.reason.trim() && (decision.status!=='verified' || decision.policyValid),'Invalid target decision');
  for(const [file,hash] of Object.entries(capture.files))check(digest(evidenceBytes(join(a.workspace,file)))===hash.candidateSha256,'Captured proof file changed after grant revocation');
  const info=await evidence(a.dir,b,capture,signal);
  if(decision.policyValid){
    check(Object.keys(capture.files).length && Object.keys(capture.files).every(n=>c.editable.includes(n)) && typeof info.artifacts['after/build.log']==='string','Missing policy-checked source or real build diagnostic');
    if(decision.status==='verified') check(info.artifacts['after/evidence.json'] && info.artifacts['discovery-after/inventory.json'] && json(join(a.dir,'after','build.json')).exit_code===0,'Missing independently tested control/discovery evidence');
  }else check(!info.afterOut,'Policy-invalid target should never reach the native build');
  const exhausted=a.k===cap && decision.status==='rejected';
  const result:TargetResult={...capture,k:a.k,status:exhausted?'exhausted':decision.status,policyValid:decision.policyValid,reason:exhausted?`Attempt limit ${cap}: ${decision.reason}`:decision.reason,
    diagnostic:decision.diagnostic??decision.reason,report:decision.report,authorReportHash:s.authorReportHash,...info};
  signal.throwIfAborted();authority(p,b);put(join(a.dir,'result.json'),{...result,checksum:digest(JSON.stringify(result))});
  signal.removeEventListener('abort',s.abort);handles.delete(a);active.delete(dirname(a.dir));return result;
}
