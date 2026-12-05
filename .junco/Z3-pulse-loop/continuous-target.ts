import { existsSync, lstatSync, mkdirSync } from 'node:fs';
import { basename, join } from 'node:path';
import { isDeepStrictEqual as same } from 'node:util';
import { syntax } from 'junco';
import { withCollectionRunner } from './collection-runner.ts';
import type { Assessment, CampaignRuntime, TargetSummary } from './continuous-types.ts';
import { freezeDiscovery, observedWitnesses, scanDiscovery, seal, type Witness } from './discovery.ts';
import { evaluationPaths, type Analysis } from './evaluation.ts';
import { check, digest } from './publication.ts';
import { proofWorkspace, snapshotWorkspace, type RecoveryWorkspace } from './recovery-tools.ts';
import { reviewedHooks } from './rule-edit.ts';
import { current, evidenceBytes, isPrivateCampaign } from './state.ts';
import { admitGenerator, bindOffer, closeActivity, generatorReturn, offerHistory, targetTask, type ProofTask, type TargetChoice } from './target.ts';
import { reserveTargetAttempt, revokeTargetAttempt, targetLedger, targetWorkspace, type TargetAttempt } from './target-attempt.ts';
import { retainPrivatePromotion, verificationLedger } from './target-gate.ts';
import { verifiedCache, verifyTarget } from './target-verify.ts';
import { addToLibrary, checkTheorySource, moduleOf, readReview, reviewTask, theoryCap, theoryTask, verifyTheory, type TheoryRequest } from './theory.ts';
import type { Guidance } from './supervisor.ts';

export interface TargetRound {
  readonly benched:boolean;
  readonly targetId:string|null;
  readonly reason:string;
  generate():Promise<ProofTask|null>;
  propose(settlement:unknown):Promise<Assessment>;
  assess(settlement:unknown):Promise<Assessment>;
  grant():RecoveryWorkspace|undefined;
  summary():TargetSummary;
  abandon(why:string):void;
  close():void;
}

export async function openTargetRound(rt:CampaignRuntime,iteration:number,ordinal:number,beforeOut:string,before:Analysis,extras:{guidance:Guidance;skip?:string}):Promise<TargetRound> {
  const p=rt.paths,parent={...rt.parent},stop=new AbortController(),signal=AbortSignal.any([rt.signal,stop.signal]);
  function bound() {
    signal.throwIfAborted();
    check(rt.paths===p && isPrivateCampaign(p) && current(p)===iteration && same(parent,rt.parent) && p.reviewedUpstream===parent.M &&
      JSON.parse(evidenceBytes(join(p.state,'.pulse-local.json')).toString()).tip===parent.P,'Stale or nonprivate target round');
  }
  bound();
  check(before.sha===parent.P && /^[0-9a-f]{64}$/.test(before.evaluator),'Wrong green control identity');
  const baselineRoot=join(p.state,'baseline',parent.P,before.evaluator),name=basename(beforeOut);
  check(/^attempt-[A-Za-z0-9]+$/.test(name) && beforeOut===join(baselineRoot,name) && p.base,'Expected the private green-parent baseline');
  const completion=JSON.parse(evidenceBytes(join(baselineRoot,'complete.json')).toString());
  check(completion.name===name && completion.digest===digest(JSON.stringify(before)),'Unsealed or changed green baseline');
  await verificationLedger(p,iteration-1,signal,ordinal);
  const seed=p.base;
  const f=await withCollectionRunner(rt.collection,rt.recorder,p.worktree,run=>freezeDiscovery(p,parent,iteration,seed,ordinal,before,run,signal),rt.trace);
  // A benched round keeps only discovery/round.json: the ordinal advances and no offer is made.
  if(extras.skip)return {benched:true,targetId:null,reason:extras.skip,generate:async()=>null,
    propose:async()=>{throw Error('Benched round has no generator');},assess:async()=>{throw Error('Benched round has no author');},grant:()=>undefined,
    summary:()=>({kind:'target',cohort:f.header.cohort,ordinal:f.header.ordinal,seed:f.header.seed,attempted:0,counts:{},queryCounts:{},eligible:0,offered:[],hooks:[],attempt:0}),
    abandon(){stop.abort();},close(){stop.abort();}};
  const scan=await scanDiscovery(p,f,beforeOut,before,rt.collection,rt.recorder,signal,rt.trace);
  const ids=new Set(observedWitnesses(f.header.cohort,scan.inventory).keys()),history=offerHistory(p.state,f.header,ids);
  const hooks=ids.size ? await reviewedHooks(p,parent.P,signal) : [];
  const {offer,offerHash}=bindOffer(f,scan.dir,scan.inventory,history,hooks);
  const q=evaluationPaths(p,beforeOut), checker=q.checker;
  let phase:'ready'|'busy'|'generator'|'author'|'theory-author'|'review'|'done'='ready', choice:TargetChoice|undefined;
  let task:ProofTask|undefined, attempt:TargetAttempt|undefined, workspace:RecoveryWorkspace|undefined, reason='', last:TargetSummary['last'];
  let theory:{req:TheoryRequest;w:Witness;module:string;dir:string;k:number;task?:ProofTask;source?:string;last?:{status:string;reason:string}}|undefined;
  function terminal(outcome:'empty'|'deferred'|'exhausted'|'verified',why:string) {
    signal.throwIfAborted();
    closeActivity(f,{iteration,ordinal,outcome,targetId:choice?.w.id??null,head:rt.parent.P},attempt?.k??0);
    phase='done';reason=why;
  }
  async function admit(taskToSend:ProofTask) {
    bound();check(choice,'Missing sealed generator assignment');
    const {w,hook}=choice, binding={...parent,iteration,evaluator:before.evaluator,discoveryVersion:f.header.discoveryVersion,targetId:w.id,hook:hook.hook,offerHash,selectionHash:f.selectionHash,taskId:taskToSend.taskId};
    const a=await reserveTargetAttempt(p,binding,[hook.module,...hook.tests],signal);
    task=taskToSend;attempt=a;
    seal(join(f.dir,`author-${a.k}.json`),{task,requestHash:digest(evidenceBytes(join(a.dir,'request.json')))});
    workspace=await targetWorkspace(a,()=>phase==='author' && attempt===a && same(parent,rt.parent),signal);
    bound();phase='author';return task;
  }
  // A theory round never closes the gap: it is sealed deferred or exhausted with no target and no attempts.
  function endTheory(outcome:'theory'|'exhausted'|'deferred',why:string):Assessment {
    terminal(outcome==='theory'?'deferred':outcome,why);return {outcome,reason:why};
  }
  function authorTheory(previous?:{reason:string;diagnostic:string}):Assessment {
    const t=theory!;t.k++;
    const root=join(t.dir,`attempt-${t.k}`);mkdirSync(root,{mode:0o700});
    workspace=snapshotWorkspace({root:join(root,'ws'),fstar:join(q.worktree,'fstar'),library:rt.library.dir,create:t.module,seed:t.source,
      active:()=>phase==='theory-author' && same(parent,rt.parent) && current(p)===iteration});
    t.task=theoryTask({iteration,req:t.req,w:t.w,module:t.module,library:rt.library.entries,guidance:extras.guidance.ProofAuthor,previous:previous&&{task:t.task!,...previous}});
    if(previous)t.last={status:'rejected',reason:previous.reason};
    phase='theory-author';
    return {outcome:'retry',reason:previous?.reason??'',task:t.task};
  }
  function startTheory(req:TheoryRequest,w:Witness):Assessment {
    const module=moduleOf(req);
    if(rt.library.entries.some(e=>e.module===module) || existsSync(join(q.worktree,'fstar',module+'.fst')))return endTheory('deferred',`Theory law already in the library: ${module}`);
    const dir=join(p.state,'runs',String(iteration),'theory');mkdirSync(dir,{mode:0o700});
    seal(join(dir,'request.json'),{...req,module,witness:w.id,parent:parent.P});
    theory={req,w,module,dir,k:0};
    return authorTheory();
  }
  async function assessTheory(settlement:unknown):Promise<Assessment> {
    const t=theory!;let report:string;
    try { bound();check(workspace?.active(),'Expired author grant'); }
    finally { workspace=undefined;phase='busy'; }
    try { report=syntax.finalText(settlement,'ProofAuthor'); }
    catch(e){ return endTheory('deferred',e instanceof Error?e.message:'Abnormal ProofAuthor settlement'); }
    if(/^INFEASIBLE\s*:/i.test(report.trim()))return endTheory('exhausted','ProofAuthor reported infeasibility');
    const root=join(t.dir,`attempt-${t.k}`);
    t.source=evidenceBytes(join(root,'ws','fstar','theories',t.module+'.fst')).toString();
    const policy=checkTheorySource(t.module,t.source);
    const verdict=policy?{ok:false as const,reason:policy,diagnostic:policy}:await verifyTheory({fstarExe:p.fstarExe,opamSwitch:p.opamSwitch,flat:join(q.worktree,'fstar'),
      z3:join(q.z3Install,'bin/z3'),cache:join(p.state,'theories','cache',parent.P),seedCache:verifiedCache(beforeOut,before),dir:root,library:rt.library.dir,
      module:t.module,source:t.source,runWith:fn=>withCollectionRunner(rt.collection,rt.recorder,p.worktree,fn,rt.trace),signal});
    seal(join(root,'result.json'),{k:t.k,...verdict});
    bound();
    if(!verdict.ok)return t.k>=theoryCap?endTheory('exhausted',`Attempt limit ${theoryCap}: ${verdict.reason}`):authorTheory(verdict);
    phase='review';
    return {outcome:'retry',reason:'F* verified the module; statement review',task:reviewTask(iteration,t.req,t.module,t.source),role:'TargetGenerator'};
  }
  function review(settlement:unknown):Assessment {
    check(theory?.source,'No theory candidate under review');
    const t=theory!;phase='busy';
    const r=readReview(settlement,iteration,t.source!);
    seal(join(t.dir,`attempt-${t.k}`,'review.json'),r);
    if('deferred' in r)return endTheory('deferred',r.deferred);
    if(!r.accept)return t.k>=theoryCap?endTheory('exhausted',`Attempt limit ${theoryCap}: reviewer rejected the statement: ${r.reason}`)
      :authorTheory({reason:`Reviewer rejected the statement: ${r.reason}`,diagnostic:r.reason});
    addToLibrary(rt.library,{module:t.module,theory:t.req.theory,name:t.req.name,law:t.req.law,lemma:r.lemma,statement:r.statement,base:parent.M},t.source!);
    return endTheory('theory',`Theory lemma ${t.module}.${r.lemma} accepted into the library`);
  }
  return {
    benched:false,
    get targetId(){return choice?.w.id??null;},
    get reason(){return reason;},
    grant(){return (phase==='author'||phase==='generator'||phase==='theory-author') && !signal.aborted ? workspace : undefined;},
    summary(){
      const {cohort,ordinal:o,seed}=f.header,{attempted,counts,queryCounts}=scan.inventory;
      const selected=choice && {witness:choice.w,hook:choice.hook.hook,module:choice.hook.module,tests:choice.hook.tests,
        obligation:choice.proposal.obligation,positive:choice.proposal.positive,negative:choice.proposal.negative};
      return {kind:'target',cohort,ordinal:o,seed,attempted,counts,queryCounts,eligible:offer.eligible,offered:offer.offered,
        hooks:hooks.map(h=>h.hook),selected,attempt:attempt?.k??0,last,
        theory:theory&&{module:theory.module,theory:theory.req.theory,law:theory.req.law,example:theory.req.example,witness:theory.w.id,attempt:theory.k,last:theory.last}};
    },
    abandon(why){
      if(phase!=='done'){
        if(phase==='author' && attempt)revokeTargetAttempt(attempt);
        workspace=undefined;
        closeActivity(f,{iteration,ordinal,outcome:'deferred',targetId:choice?.w.id??null,head:rt.parent.P},attempt?.k??0);
        phase='done';reason=why;
      }
      stop.abort();
    },
    close(){
      if(phase==='author' && attempt)revokeTargetAttempt(attempt);
      workspace=undefined;phase='done';stop.abort();
    },
    async generate(){
      bound();check(phase==='ready','Duplicate generator activation');phase='busy';
      check(!lstatSync(join(f.dir,'generator.json'),{throwIfNoEntry:false}),'Existing generator admission in fresh private round');
      if(!offer.offered.length || !hooks.length){terminal('empty',offer.eligible?'No reviewed insertion sites for this parent':'No actionable native witnesses');return null;}
      task=admitGenerator(f,offer,{library:rt.library.entries,guidance:extras.guidance.TargetGenerator});
      workspace=await proofWorkspace(p.repo,parent.P,[],()=>phase==='generator' && same(parent,rt.parent) && isPrivateCampaign(p) && current(p)===iteration,signal);
      bound();phase='generator';return task;
    },
    async propose(settlement){
      bound();
      if(phase==='review')return review(settlement);
      check(phase==='generator' && task && workspace?.active(),'Missing or duplicate generator settlement');
      phase='busy';workspace=undefined;
      const parsed=generatorReturn(f,offer,checker,{taskId:task.taskId,value:settlement},extras.guidance.ProofAuthor);
      if('deferred' in parsed){terminal('deferred',parsed.deferred);return {outcome:'deferred',reason:parsed.deferred};}
      if('theory' in parsed)return startTheory(parsed.theory,parsed.w);
      choice=parsed;return {outcome:'retry',reason:'',task:await admit(parsed.task)};
    },
    async assess(settlement){
      if(phase==='theory-author' && theory)return assessTheory(settlement);
      check(phase==='author' && attempt && task && choice,'Missing or duplicate author settlement');
      const a=attempt,priorTask=task,{w,hook,proposal}=choice;
      let report:string;
      try {
        bound();check(workspace?.active(),'Expired author grant');
        try { report=syntax.finalText(settlement,'ProofAuthor'); }
        catch(e){
          const why=e instanceof Error?e.message:'Abnormal ProofAuthor settlement';
          seal(join(f.dir,'author-deferred.json'),{k:a.k,taskId:task.taskId,reason:why});
          terminal('deferred',why);return {outcome:'deferred',reason:why};
        }
        phase='busy';
      } finally { workspace=undefined;revokeTargetAttempt(a); }
      const r=await verifyTarget(p,f,beforeOut,w,a,report,rt.collection,rt.recorder,signal,rt.trace);
      last={status:r.status,reason:r.reason,diagnostic:r.diagnostic,report:r.report};
      bound();
      if(r.status==='rejected') {
        const next=targetTask(f,checker,w,hook,proposal,{task:priorTask,reason:r.reason,diagnostic:r.diagnostic},extras.guidance.ProofAuthor);
        return {outcome:'retry',reason:r.reason,task:await admit(next)};
      }
      if(r.status==='verified') {
        const sealed=await targetLedger(p,a.binding,signal);
        check(sealed.count===a.k && sealed.status==='verified' && same(sealed.last,r),'Stale verified candidate before private promotion');
        bound();await rt.promote(a.workspace,r.tree,join(a.dir,'attempt.patch'));
        await retainPrivatePromotion(p,f,w,a,r,rt.parent.P,signal);
      }
      terminal(r.status,r.reason);return {outcome:r.status,reason:r.reason};
    },
  };
}
