import { mkdir, mkdtemp } from 'node:fs/promises';
import { basename, dirname, join } from 'node:path';
import { graph, syntax } from 'junco';
import { withCollectionRunner } from './collection-runner.ts';
import type { Assessment, CampaignRuntime, ProofRound } from './continuous-types.ts';
import { analyze, evaluatorIdentity, failedBuildEvidence, must, prCandidateFailure, regress, type Analysis, type Run } from './evaluation.ts';
import { check, digest, oid, type Parent } from './publication.ts';
import { beginRecovery, proofDiagnostic, type Recovery } from './recovery.ts';
import { recoveryWorkspace, type RecoveryWorkspace } from './recovery-tools.ts';
import { nextRecovery, prepareRecovery, verifyRecovery, type RecoveryResult } from './recovery-verify.ts';
import { current, evidenceBytes, isPrivateCampaign, ownedDirectory, saveEvidence } from './state.ts';
import type { ProofTask } from './target.ts';
import type { BuildFailure } from './factory-cards.ts';

export type RepairRound = ProofRound & {start():Promise<ProofTask|null>};
type Base = {before:Analysis;out:string;failure?:BuildFailure};
type Last = {r:Recovery;result:RecoveryResult;seal:string;diagnostic:string};
type Chain = {initial:Recovery;task:ProofTask;attempts:number;rejected:Set<string>;last?:Last;unsettled:boolean};
type Control = {base:Base;analysisHash:string;parent:Parent;chain?:Chain};
// Fresh service, fresh state. Paths or JSON found on disk cannot introduce a cached control or a retry.
const controls=new WeakMap<CampaignRuntime,Control>();
const limit=99;
const git=(cwd:string,signal:AbortSignal,...args:string[])=>must(['/usr/bin/git','--no-optional-locks','-c','core.hooksPath=/dev/null','-c','core.fsmonitor=false','-c','protocol.allow=never','-c','protocol.file.allow=always',...args],{cwd,signal});
const runWith=<T>(rt:CampaignRuntime,fn:(run:Run)=>Promise<T>)=>withCollectionRunner(rt.collection,rt.recorder,rt.paths.worktree,fn,rt.trace);
const put=(path:string,data:unknown)=>saveEvidence(path,JSON.stringify(data)+'\n',true);
const analysisHash=(a:Analysis)=>digest(JSON.stringify(a));
const sameParent=(a:Parent,b:Parent)=>a.H===b.H && a.M===b.M && a.P===b.P;

async function boundTree(rt:CampaignRuntime,t:Parent) {
  const {paths:p,signal}=rt;signal.throwIfAborted();
  check(isPrivateCampaign(p) && sameParent(rt.parent,t) && p.reviewedUpstream===t.M,'Unbound or changed private repair parent');
  const [ref,head,dirty]=await Promise.all([
    git(p.repo,signal,'rev-parse',`refs/pulse/parents/${oid(t.H)}/${oid(t.M)}`,`${oid(t.P)}^{tree}`),
    git(p.worktree,signal,'rev-parse','HEAD','HEAD^{tree}'),git(p.worktree,signal,'status','--porcelain','--ignored','--untracked-files=all'),
  ]);
  const tree=oid(ref.trimEnd().split('\n')[1]??'');
  check(ref===`${t.P}\n${tree}\n` && head===ref && !dirty,'Private control is not the clean retained parent');
  return tree;
}

export async function startBaseline(rt:CampaignRuntime):Promise<Base> {
  const {paths:p,signal}=rt,t={...rt.parent};
  const [tree,evaluator]=await Promise.all([boundTree(rt,t),evaluatorIdentity(p,signal)]);
  const old=controls.get(rt);
  if(old && sameParent(old.parent,t) && old.base.before.evaluator===evaluator){
    const {base}=old;
    check(base.before.tree===tree && analysisHash(base.before)===old.analysisHash,'Changed in-memory control');
    const checked=await analyze(p,base.out,t.P,signal);
    check(analysisHash(checked)===old.analysisHash,'Changed same-run control evidence');return base;
  }
  check(!old?.chain?.unsettled,'Attempt still active on the previous parent');
  const root=join(p.state,'baseline',t.P,evaluator);
  await mkdir(dirname(root),{recursive:true,mode:0o700});
  check(!(ownedDirectory(dirname(root),true).mode&0o077),'Untrusted private baseline root');
  // No complete.json lookup: a new process or a newly promoted P has to build its own checker.
  await mkdir(root,{mode:0o700,recursive:true});check(!(ownedDirectory(root,true).mode&0o077),'Untrusted control directory');
  const out=await mkdtemp(join(root,'attempt-'));
  const built=await runWith(rt,run=>regress(p,out,signal,run)), before=await analyze(p,out,t.P,signal);
  check(before.sha===t.P && before.tree===tree && before.evaluator===evaluator && before.buildOk===built && sameParent(rt.parent,t),'Wrong private control build');
  if(built)check(prCandidateFailure(before)===null && before.evidenceSha256===digest(evidenceBytes(join(out,'evidence.json'))),'Private control did not pass the strict 242-case gate');
  else check(before.tested===0 && !before.ciPass && before.evidenceSha256===digest(evidenceBytes(join(out,'failed-build.json'))),'Unattributable failed private control');
  const failure=built?undefined:await diagnose({before,out},t.M).then(({file,line,name,diagnostic})=>({file,line,name,diagnostic}));
  const base={before,out,failure},hash=analysisHash(before);
  if(built)put(join(root,'complete.json'),{name:basename(out),digest:hash});
  controls.set(rt,{base,analysisHash:hash,parent:t});return base;
}

async function diagnose(base:Base,upstream:string) {
  const {sha,tree,evaluator,evidenceSha256}=base.before;
  const red=await failedBuildEvidence(base.out,sha,tree,upstream,evaluator,true,true);
  check(red && digest(red.inventory)===evidenceSha256 && evidenceBytes(join(base.out,'failed-build.json')).equals(Buffer.from(red.inventory)),'Changed or unattributable inherited proof failure');
  return proofDiagnostic(red.log,n=>{check('fstar/'+n===red.file,'Ambiguous failed module');return red.source;});
}

async function initialRepair(rt:CampaignRuntime,dir:string,base:Base):Promise<Recovery> {
  const {paths:p,signal,parent:t}=rt, diagnosis=await diagnose(base,t.M);
  // An unchanged lemma may still fail because of local dependency changes. Reproduce in a separate cold M checkout.
  if((await git(p.repo,signal,'diff','--name-only',t.M,t.P,'--','.',':(exclude).junco/Z3-pulse-loop/**')).trim()){
    const at=join(dir,'official-reproduction'),w=join(at,'input'),out=join(at,'build');
    await mkdir(at,{mode:0o700});await mkdir(w,{mode:0o700});
    await git(w,signal,'init','--template=','-q');await git(w,signal,'fetch','--depth=1','--no-tags','--no-recurse-submodules','--',p.repo,t.M);
    await git(w,signal,'switch','--detach','--no-overwrite-ignore',t.M);
    const q={...p,worktree:w};check(!await runWith(rt,run=>regress(q,out,signal,run)),'Official source does not reproduce the private failure');
    const before=await analyze(q,out,t.M,signal),official=await diagnose({before,out},t.M);
    check(official.name===diagnosis.name && official.file===diagnosis.file && official.diagnostic===diagnosis.diagnostic,'Different failure in official reproduction');
  }
  const evaluator=base.before.evaluator;
  return {...t,pr:null,evaluator,...diagnosis,out:base.out,dir:join(p.state,'proof-recovery',t.H,t.M,t.P,'direct-edit',evaluator)};
}

function assignment(r:Recovery,last?:Last){
  const retry=last ? [`Checkpoint rejected attempt ${last.result.tree || '(no edit)'}: ${last.result.reason}`,`Current checkout: ${r.priorDiagnostic}`,`Untrusted diagnostic excerpt: ${last.diagnostic}`] : [];
  return [...retry,`Original strict F* failure: ${r.diagnostic} in ${r.name} (${r.file}:${r.line}).`,
    `Parent declaration (untrusted source):\n${r.source}`,
    'Use read_proof and edit_proof on the registered F* modules. Repair the latest failing declaration, including a later module or checked test when the original proof now passes. Preserve every signature, computation, existing assertion and negative test. Only implemented proof bodies and proved helper lemmas may change. In tests, keep the old body unchanged; additional checked proof steps may be prepended.',
    'The host runs the strict native build and all 242 control cases. Report the actual edits or return INFEASIBLE: followed by the reason.'].join('\n\n');
}

export async function openRepairRound(rt:CampaignRuntime,iteration:number,base:Base):Promise<RepairRound> {
  const {paths:p,signal}=rt,control=controls.get(rt),t={...rt.parent};
  check(control && sameParent(control.parent,t) && control.base.out===base.out && control.analysisHash===analysisHash(base.before) && !base.before.buildOk,'Missing same-run failed control');
  const dir=join(p.state,'runs',String(iteration));
  check(iteration>0 && Number.isSafeInteger(iteration) && current(p)===iteration && !(ownedDirectory(dir,true).mode&0o077),'Wrong private repair round');
  check(await boundTree(rt,t)===base.before.tree,'Stale repair control');
  const admissions=join(dir,'repair-attempts');await mkdir(admissions,{mode:0o700});
  if(!control.chain){
    const initial=await initialRepair(rt,dir,base);
    const task=graph.nodes.Task.create({kind:'prompt',text:assignment(initial),spec:'Repair the diagnosed compiler failure under the existing proof contracts.'});
    control.chain={initial,task,attempts:0,rejected:new Set(),unsettled:false};
  }
  const chain=control.chain;
  check(!chain.unsettled,'Duplicate repair round or unsettled private edit');chain.unsettled=true;
  let phase:'new'|'preparing'|'author'|'verifying'|'done'|'closed'='new',active:RecoveryWorkspace|undefined,r:Recovery;
  const live=()=>!signal.aborted && controls.get(rt)===control && sameParent(rt.parent,t) && current(p)===iteration;
  const checked=()=>{signal.throwIfAborted();check(live() && phase!=='closed','Stale private repair attempt');};
  const settle=(outcome:Assessment['outcome'],reason:string):Assessment=>{
    const last=chain.last;
    put(join(dir,'repair.json'),{kind:'build-repair',iteration,...t,evaluator:base.before.evaluator,failedOut:base.out,taskId:chain.task.taskId,
      attempts:chain.attempts,outcome,reason,attempt:last?.r.dir??null,resultSha256:last?.seal??null,tree:last?.result.tree||null,patch:last?.result.patch||null});
    phase='done';chain.unsettled=false;return {outcome,reason};
  };
  const admit=async()=>{
    checked();check(chain.attempts<limit,'Repair attempt budget exhausted');phase='preparing';
    check(await boundTree(rt,t)===base.before.tree && await evaluatorIdentity(p,signal)===base.before.evaluator,'Changed repair parent or evaluator');
    const last=chain.last;
    if(last){
      check(last.seal===digest(evidenceBytes(join(last.r.dir,'result.json'))),'Changed predecessor repair seal');
      r=await nextRecovery(p,last.r,last.result,signal);
    }else{
      r=chain.initial;await beginRecovery(r);await prepareRecovery(p,r,signal);
    }
    const task=last?{...chain.task,text:assignment(r,last)}:chain.task;
    const k=chain.attempts+1;
    const workspace=await recoveryWorkspace(r,()=>phase==='author' && chain.attempts===k && live(),signal);
    checked();put(join(admissions,`${k}.json`),{iteration,k,...t,evaluator:r.evaluator,dir:r.dir,failedOut:r.out,
      requestSha256:digest(evidenceBytes(join(r.dir,'request.json'))),previous:last?.seal??null,task});
    chain.attempts=k;chain.task=task;active=workspace;phase='author';return task;
  };
  return {
    async start(){checked();check(phase==='new','Duplicate private proof dispatch');
      if(chain.attempts>=limit){settle('exhausted',`Attempt limit ${limit} on unchanged red control; waiting for a changed authorized parent`);return null;}
      return admit();
    },
    grant:()=>phase==='author' && live()?active:undefined,
    summary(){
      const {file,line,name,diagnostic}=chain.initial,last=chain.last;
      return {kind:'repair',file,line,name,diagnostic,attempt:chain.attempts,
        last:last&&{status:last.result.status,reason:last.result.reason,diagnostic:last.diagnostic}};
    },
    close(){active=undefined;phase='closed';},
    async assess(value){
      check(phase==='author' && active,'Stale ProofAuthor settlement');
      let report:string;
      try{checked();report=syntax.finalText(value,'ProofAuthor');check(report.trim(),'Empty ProofAuthor settlement');}
      finally{active=undefined;phase='verifying';}
      const k=chain.attempts,infeasible=/^INFEASIBLE\s*:/i.test(report.trim());
      put(join(admissions,`${k}.return.json`),{iteration,k,taskId:chain.task.taskId,report});
      const result=await runWith(rt,run=>verifyRecovery(p,r,signal,run,{rejected:chain.rejected,infeasible}));
      checked();check(await boundTree(rt,t)===base.before.tree,'Repair binding changed during verification');
      const bytes=evidenceBytes(join(r.dir,'result.json')),record=JSON.parse(bytes.toString());
      check(record.requestSha256===digest(JSON.stringify(r)) && record.tree===result.tree && record.status===result.status && record.patch===result.patch && record.out===join(r.dir,'after') && record.reason===result.reason && record.ciPass===result.ciPass && record.tested===result.tested,'Stale private repair verdict');
      if(result.patch)check(result.patch===join(r.dir,'attempt.patch') && record.patchSha256===digest(evidenceBytes(result.patch)),'Private patch changed');
      const last={r,result,seal:digest(bytes),diagnostic:typeof record.diagnostic==='string'?record.diagnostic:result.reason};
      chain.last=last;
      if(result.status==='verified'){
        check(result.ciPass && result.tested===242 && !!result.patch && record.evidenceSha256===digest(evidenceBytes(join(result.out,'evidence.json'))),'Unsealed private recovery success');
        checked();await rt.promote(join(r.dir,'candidate'),oid(result.tree),result.patch);return settle('verified',result.reason);
      }
      if(result.patch){chain.rejected.add(record.patchSha256);chain.rejected.add(result.tree);}
      chain.task={...chain.task,history:[...chain.task.history,{node:'Checkpoint',desc:result.reason,handoff:last.diagnostic}]};
      if(k===limit || infeasible || ['Repeated rejected proof patch or tree','No proof files edited'].includes(record.detail))return settle('exhausted',k===limit?`Attempt limit ${limit}: ${result.reason}`:infeasible?'ProofAuthor reported infeasibility':result.reason);
      return {outcome:'retry',reason:result.reason,task:await admit()};
    },
  };
}
