import { lstatSync } from 'node:fs';
import { basename, join } from 'node:path';
import { isDeepStrictEqual as same } from 'node:util';
import { syntax } from 'junco';
import { withCollectionRunner } from './collection-runner.ts';
import type { CampaignRuntime, TargetSummary } from './continuous-types.ts';
import { freezeDiscovery, observedWitnesses, scanDiscovery, seal } from './discovery.ts';
import { evaluationPaths, type Analysis } from './evaluation.ts';
import { check, digest } from './publication.ts';
import { proofWorkspace, type RecoveryWorkspace } from './recovery-tools.ts';
import { reviewedHooks } from './rule-edit.ts';
import { current, evidenceBytes, isPrivateCampaign } from './state.ts';
import { admitGenerator, bindOffer, closeActivity, generatorReturn, offerHistory, targetTask, type ProofTask, type TargetChoice } from './target.ts';
import { reserveTargetAttempt, revokeTargetAttempt, targetLedger, targetWorkspace, type TargetAttempt } from './target-attempt.ts';
import { retainPrivatePromotion, verificationLedger } from './target-gate.ts';
import { verifyTarget } from './target-verify.ts';

export interface TargetRound {
  readonly targetId:string|null;
  readonly reason:string;
  generate():Promise<ProofTask|null>;
  propose(settlement:unknown):Promise<ProofTask|null>;
  assess(settlement:unknown):Promise<{task?:ProofTask;outcome:'retry'|'verified'|'rejected'|'exhausted'|'deferred';reason:string}>;
  grant():RecoveryWorkspace|undefined;
  summary():TargetSummary;
  abandon(why:string):void;
  close():void;
}

export async function openTargetRound(rt:CampaignRuntime,iteration:number,ordinal:number,beforeOut:string,before:Analysis):Promise<TargetRound> {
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
  const scan=await scanDiscovery(p,f,beforeOut,before,rt.collection,rt.recorder,signal,rt.trace);
  const ids=new Set(observedWitnesses(f.header.cohort,scan.inventory).keys()),history=offerHistory(p.state,f.header,ids);
  const hooks=ids.size ? await reviewedHooks(p,parent.P,signal) : [];
  const {offer,offerHash}=bindOffer(f,scan.dir,scan.inventory,history,hooks);
  const checker=evaluationPaths(p,beforeOut).checker;
  let phase:'ready'|'busy'|'generator'|'author'|'done'='ready', choice:TargetChoice|undefined;
  let task:ProofTask|undefined, attempt:TargetAttempt|undefined, workspace:RecoveryWorkspace|undefined, reason='', last:TargetSummary['last'];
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
  return {
    get targetId(){return choice?.w.id??null;},
    get reason(){return reason;},
    grant(){return (phase==='author'||phase==='generator') && !signal.aborted ? workspace : undefined;},
    summary(){
      const {cohort,ordinal:o,seed}=f.header,{attempted,counts,queryCounts}=scan.inventory;
      const selected=choice && {witness:choice.w,hook:choice.hook.hook,module:choice.hook.module,tests:choice.hook.tests,
        obligation:choice.proposal.obligation,positive:choice.proposal.positive,negative:choice.proposal.negative};
      return {kind:'target',cohort,ordinal:o,seed,attempted,counts,queryCounts,eligible:offer.eligible,offered:offer.offered,
        hooks:hooks.map(h=>h.hook),selected,attempt:attempt?.k??0,last};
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
      task=admitGenerator(f,offer);
      workspace=await proofWorkspace(p.repo,parent.P,[],()=>phase==='generator' && same(parent,rt.parent) && isPrivateCampaign(p) && current(p)===iteration,signal);
      bound();phase='generator';return task;
    },
    async propose(settlement){
      bound();check(phase==='generator' && task && workspace?.active(),'Missing or duplicate generator settlement');
      phase='busy';workspace=undefined;
      const parsed=generatorReturn(f,offer,checker,{taskId:task.taskId,value:settlement});
      if('deferred' in parsed){terminal('deferred',parsed.deferred);return null;}
      choice=parsed;return admit(parsed.task);
    },
    async assess(settlement){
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
        const next=targetTask(f,checker,w,hook,proposal,{task:priorTask,reason:r.reason,diagnostic:r.diagnostic});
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
