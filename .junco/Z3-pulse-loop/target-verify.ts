import { join } from 'node:path';
import { readdirSync } from 'node:fs';
import { isDeepStrictEqual } from 'node:util';
import { analyze, evaluatorIdentity, FstarCheckpointTimeout, prCandidateFailure, regress, validatePatch, type Analysis } from './evaluation.ts';
import { withCollectionRunner } from './collection-runner.ts';
import { beforeScan, measureDiscovery, observedWitnesses, reopenDiscovery, type Frozen, type Witness } from './discovery.ts';
import { check, digest } from './publication.ts';
import { evidenceBytes, ownedDirectory, type Paths } from './state.ts';
import { CandidateRejection, pinnedProofParser, recoveryBuildDiagnostic } from './recovery-verify.ts';
import { reviewedHooks, checkRuleEdit } from './rule-edit.ts';
import { captureTargetAttempt, finishTargetAttempt, type reserveTargetAttempt } from './target-attempt.ts';
import { verificationLedger, targetFailure, unchangedDiscoveryErrors, verifyPromoted } from './target-gate.ts';
import type { Offer } from './target.ts';

type Attempt = Awaited<ReturnType<typeof reserveTargetAttempt>>;
type Collection = Parameters<typeof withCollectionRunner>[0];
type Recorder = Parameters<typeof withCollectionRunner>[1];
type Trace = Parameters<typeof withCollectionRunner>[4];
const fileHash=(name:string)=>digest(evidenceBytes(name));
export function verifiedCache(out:string,a:Analysis) {
  const path=join(out,'evidence.json'), cache=join(out,'fstar-cache');
  check(fileHash(path)===a.evidenceSha256,'Baseline compiler cache evidence changed');
  const inventory=JSON.parse(evidenceBytes(path).toString()); ownedDirectory(cache,true);
  const files=readdirSync(cache);
  // Extra unsealed sidecars cannot seed a build. Cold verification remains valid.
  if (!files.length || !files.every(n=>n.endsWith('.checked') && Object.hasOwn(inventory,'fstar-cache/'+n))) return undefined;
  for(const n of files) check(fileHash(join(cache,n))===inventory['fstar-cache/'+n],'Changed checked-module cache');
  return cache;
}
export async function verifyTarget(p:Paths,f:Frozen,beforeOut:string,w:Witness,attempt:Attempt,authorReport:string,collection:Collection,recorder:Recorder,signal:AbortSignal,trace?:Trace) {
  const b=attempt.binding, {H,M,P,iteration,evaluator,discoveryVersion}=f.header;
  check(p.reviewedUpstream===M && b.H===H && b.M===M && b.P===P && b.iteration===iteration && b.evaluator===evaluator && b.discoveryVersion===discoveryVersion && b.selectionHash===f.selectionHash && b.targetId===w.id,'Stale candidate assessment binding');
  const bytes=evidenceBytes(join(f.dir,'offer.json')), offer:Offer=JSON.parse(bytes.toString());
  check(digest(bytes)===b.offerHash && offer.selectionHash===f.selectionHash && offer.offered.some(v=>isDeepStrictEqual(v,w)), 'Candidate not bound to sealed host offer');
  const cap=await captureTargetAttempt(p,attempt,signal,authorReport);
  if(cap.kind!=='candidate') return cap.result;
  const q={...p,worktree:attempt.workspace};
  const finish=(status:'verified'|'rejected'|'exhausted',policyValid:boolean,reason:string,report:unknown,diagnostic='')=>finishTargetAttempt(p,attempt,{status,policyValid,reason,diagnostic,report},signal);
  await pinnedProofParser(p);
  const hooks=await reviewedHooks(q,P,signal);
  check(isDeepStrictEqual(offer.hooks,hooks),'Reviewed hook registry or parent changed');
  try {
    await checkRuleEdit(q,P,b.hook,cap.changes,signal);
    await validatePatch(q,P,q.worktree,undefined,signal);
  } catch(e) {
    signal.throwIfAborted();
    if(e instanceof CandidateRejection || e instanceof Error && (e.message==='Unclosed proof comment' || e.message.startsWith('new unsafe proof marker or flag in ')))
      return finish('rejected',false,e.message,{phase:'rule edit policy'},e.message);
    throw e;
  }
  check(await evaluatorIdentity(q,signal)===evaluator,'Strict candidate evaluator changed');
  const before=await analyze(p,beforeOut,P,signal), dir=beforeScan(f);
  check(before.tree===f.header.tree && before.evaluator===evaluator && prCandidateFailure(before)===null && fileHash(join(dir,'inventory.json'))===offer.beforeHash,'Missing original green control or discovery inventory');
  const baseline=await withCollectionRunner(collection,recorder,p.worktree,run=>reopenDiscovery(p,f,beforeOut,before,dir,run,signal),trace);
  check(isDeepStrictEqual(observedWitnesses(f.header.cohort,baseline).get(w.id),w),'Unreproducible selected witness');
  const ledger=await verificationLedger(p,iteration-1,signal), out=join(attempt.dir,'after');
  let tail='';
  const onStderr=(chunk:string)=>{tail=(tail+chunk.slice(-8192)).slice(-8192);};
  let built:boolean;
  try {
    built=await withCollectionRunner(collection,recorder,p.worktree,run=>regress(q,out,signal,(cmd,opt)=>run(cmd,{...opt,onStderr}),attempt.cache??verifiedCache(beforeOut,before)),trace);
  } catch(e) {
    signal.throwIfAborted(); if(!(e instanceof FstarCheckpointTimeout)) throw e;
    return finish('rejected',true,e.message,{phase:'F* checkpoint timeout'},tail);
  }
  const after=await analyze(q,out,P,signal);
  check(after.tree===cap.tree && after.evaluator===evaluator && after.buildOk===built,'Candidate build does not match captured tree and evaluator');
  const report={targetId:w.id,tree:cap.tree,tested:after.tested,counts:after.counts,buildHash:fileHash(join(out,'build.json')),controlHash:after.evidenceSha256??null,priorLedgerHash:ledger.digest};
  const invalid=prCandidateFailure(after);
  if(invalid) {
    // A failed build's stderr tail is C++ compiler warnings; the extracted F* error is the useful diagnostic.
    const reason=built?invalid:recoveryBuildDiagnostic(evidenceBytes(join(out,'build.log')).toString());
    return finish('rejected',true,reason,report,built?tail||reason:reason);
  }
  const dest=join(attempt.dir,'discovery-after');
  const candidate=await measureDiscovery(q,f,out,after,dest,collection,recorder,signal,trace);
  const observed=candidate.queries.find(x=>x.path===w.path && x.inputSha256===w.inputSha256 && x.checkIndex===w.checkIndex && x.unsatOrdinal===w.unsatOrdinal);
  const comparison={...report,beforeDiscoveryHash:offer.beforeHash,afterDiscoveryHash:fileHash(join(dest,'inventory.json')),beforeVerdict:w.verdict,afterVerdict:observed?.verdict??null,afterFamily:observed?.families.find(x=>x.rule===w.ruleOrStage && x.shape===w.shapeOrRepresentative)?.count??null,unchangedErrors:unchangedDiscoveryErrors(baseline,candidate)};
  const reason=targetFailure(w,baseline,candidate,before,after);
  if(reason) return finish('rejected',true,reason,comparison,`${reason}\nObserved ${w.id}: ${w.verdict} → ${observed?.verdict??'missing'}; ${observed?.reason??''}`);
  const prior=await verifyPromoted(p,ledger,out,after,join(attempt.dir,'prior-witnesses'),collection,recorder,signal,trace);
  check(prior.ledgerHash===ledger.digest,'Prior promoted witness ledger changed during verification');
  const results={...comparison,priorEvidenceHash:prior.evidenceHash};
  return prior.failure?finish('rejected',true,prior.failure,results,prior.failure):finish('verified',true,'Selected native witness improved; strict control and prior witnesses preserved',results);
}
