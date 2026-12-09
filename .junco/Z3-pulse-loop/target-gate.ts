import { closeSync, constants, fsyncSync, lstatSync, mkdirSync, openSync, realpathSync } from 'node:fs';
import { availableParallelism } from 'node:os';
import { dirname, join, relative } from 'node:path';
import { isDeepStrictEqual as same } from 'node:util';
import { withCollectionRunner } from './collection-runner.ts';
import { discoveryVersion, rotation, roundSlot, runArgs, seal, type Frozen, type Observation, type QueryObservation, type Selection, type Witness } from './discovery.ts';
import { controlRegressions, evaluationPaths, must, parseDiagnostic, prCandidateFailure, type Analysis } from './evaluation.ts';
import { branchName, check, digest, oid } from './publication.ts';
import { current, evidenceBytes, isPrivateCampaign, ownedDirectory, saveEvidence, type Paths } from './state.ts';
import type { TargetAttempt, TargetResult } from './target-attempt.ts';

const hex = (s:unknown):s is string => typeof s === 'string' && /^[a-f0-9]{64}$/.test(s);
const uint = (n:unknown):n is number => typeof n === 'number' && Number.isSafeInteger(n) && n >= 0;
const json = (p:string) => JSON.parse(evidenceBytes(p).toString('utf8'));
const partial = /^PARTIAL ([1-9]\d*)$/;
const fault = (v:string) => v==='CRASH' || v==='TIMEOUT' || v==='ERROR' || v==='PROTOCOL_ERROR';
const unknown = (v:string) => v === 'UNKNOWN' || v.startsWith('UNKNOWN ');
const safeCase = (s:string) => typeof s==='string' && !/[\x00-\x1f\x7f\\]/.test(s) && s.endsWith('.smt2') && s.split('/').every(k=>k && k!=='.' && k!=='..');
const idOf = (w:Witness) => digest(JSON.stringify([w.cohort,w.inputSha256,w.checkIndex,w.unsatOrdinal,w.ruleOrStage,w.shapeOrRepresentative]));
function witnessIdentity(w:Witness) {
  check(rotation.includes(w.cohort) && safeCase(w.path) && hex(w.inputSha256) && uint(w.checkIndex) && uint(w.unsatOrdinal) && w.unsatOrdinal>0 && w.checkIndex>=w.unsatOrdinal && w.id===idOf(w),'Invalid selected witness identity');
}
function proofCount(q:QueryObservation) {
  const n=partial.exec(q.verdict)?.[1];
  check(n && uint(q.pending) && q.pending===Number(n),'Missing or contradictory PARTIAL count');
  return q.pending;
}
function completeFamilies(q:QueryObservation, requireReadable=true) {
  const n=proofCount(q), seen=new Set<string>(); let sum=0;
  check(!q.diagnosticInvalid && q.familiesComplete && (!requireReadable || !q.reason?.includes('truncated')),'Incomplete PARTIAL family inventory or failed replay');
  for(const f of q.families) {
    const k=JSON.stringify([f.rule,f.shape]);
    check(!seen.has(k) && f.rule && f.shape && uint(f.count) && f.count>0 && uint(f.firstIndex),'Invalid or duplicate family in replay');
    seen.add(k); sum+=f.count;
  }
  check(sum===n,'Incomplete family counts in replay');
}
const selectFamily = (w:Witness,q:QueryObservation) => q.families.find(f=>f.rule===w.ruleOrStage && f.shape===w.shapeOrRepresentative);
function selected(w:Witness,o:Observation,path=w.path) {
  const qs=o.queries.filter(q=>q.path===path && q.checkIndex===w.checkIndex);
  check(qs.length===1 && qs[0]!.inputSha256===w.inputSha256 && qs[0]!.unsatOrdinal===w.unsatOrdinal,'Selected input/query or UNSAT callback changed');
  check(!qs[0]!.diagnosticInvalid,'Invalid diagnostic on selected query');
  return qs[0]!;
}
export type PromotedBound={pending:number;family:number};
function bound(w:Witness,q:QueryObservation):PromotedBound {
  check(!q.diagnosticInvalid,'Invalid promoted diagnostic');
  if(q.verdict==='ACCEPT') { check(q.pending===0,'Contradictory ACCEPT'); return {pending:0,family:0}; }
  completeFamilies(q);
  return {pending:q.pending!,family:selectFamily(w,q)?.count??0};
}
export function promotedBound(w:Witness,o:Observation) { witnessIdentity(w); return bound(w,selected(w,o)); }

// The base Observation type is also used by witnessPage; comparison needs the seals produced by measureDiscovery.
type Seals = {selectionHash:string;discoveryVersion:string;tree:string;evaluator:string;control:string};
function sealed(o:Observation): asserts o is Observation & Seals {
  const v=o as Observation & Partial<Seals>;
  check([v.selectionHash,v.discoveryVersion,v.evaluator,v.control,o.checkerSha256].every(hex) && typeof v.tree==='string','Missing authenticated discovery seals');
  oid(v.tree); oid(o.sourceSha);
}
type Scored=Observation['rows'][number] & Partial<Record<'returncode'|'reason'|'protocol_errors'|'readable_errors',unknown>>;
function faultSignature(r:Scored) {
  return [r.outcome,r.verdict,r.returncode,r.reason,r.protocol_errors,r.readable_errors];
}
function indexed(o:Observation,interactive:boolean) {
  check(o.complete && o.attempted>0 && o.attempted===o.rows.length,'Incomplete discovery scan');
  const rows=new Map<string,Scored & {queries:(QueryObservation & {observedVerdict?:string})[]}>();
  for(const r of o.rows) {
    check(safeCase(r.path) && !rows.has(r.path) && !['NOT_RUN',''].includes(r.outcome),'Missing or duplicate discovery case');
    rows.set(r.path,{...r,queries:[]});
  }
  for(const q of o.queries) {
    const r=rows.get(q.path);
    check(r && q.checkIndex===r.queries.length+1 && hex(q.inputSha256) && (!r.queries.length || q.inputSha256===r.queries[0]!.inputSha256),'Changed input or missing/duplicate query');
    if(!q.diagnosticInvalid) {
      if(q.verdict==='ACCEPT') check(q.pending===0 && (interactive ? q.familiesComplete && /^logs\/\d+\.stderr$/.test(q.raw??'') : !q.raw),'Inconsistent ACCEPT count or scoring mode');
      if(partial.test(q.verdict)) completeFamilies(q,false);
      if(q.verdict==='REJECT' || partial.test(q.verdict)) {
        check((interactive?/^logs\/\d+\.stderr$/:/^diagnostic-logs\/\d+\.stderr$/).test(q.raw??'') && (q.verdict!=='REJECT' || q.stage),'Missing native diagnostic replay or changed mode');
        if(!interactive && q.eligible) {
          check(q.evidence,'Missing batch diagnostic evidence');
          const d=parseDiagnostic(q.verdict,q.evidence);
          check(q.verdict==='REJECT' ? d.stage?.split(' ')[0]===`stage=${q.stage}` :
            same(d.families,q.families.map(f=>[f.rule,f.shape,f.count,String(f.firstIndex)])),'Batch replay inventory disagrees with scored query');
        }
      }
    }
    r.queries.push(q);
  }
  for(const [path,r] of rows) {
    if(!interactive) {
      const q=r.queries[0];
      check(r.queries.length===1 && q?.unsatOrdinal===1,'Missing or ambiguous batch measurement');
      check(q.diagnosticInvalid || q.verdict.split(' ')[0]===r.outcome,'Batch outcome disagrees with scored query');
    }
    else {
      check(r.queries.length || fault(r.outcome),`Missing session: ${path}`);
      let ordinal=0;
      for(const q of r.queries) {
        if(q.unsatOrdinal!==null) check(q.unsatOrdinal===++ordinal,'Missing or reordered UNSAT callback');
        else check(q.verdict==='SAT' || unknown(q.verdict) || q.diagnosticInvalid,'Missing UNSAT callback ordinal');
      }
    }
  }
  return rows;
}
function newFault(a:string,b:string) { return fault(b) && b!==a; }
function failedReplays(o:Observation) {
  const rows=(o as Observation & {diagnostics?: (Scored & {matches_original?:boolean;diagnostic_error?:unknown})[]}).diagnostics??[];
  return new Map(rows.map(r=>[r.path,[...faultSignature(r),r.matches_original,r.diagnostic_error]]));
}
/** Baseline faults are measurements, not improvements. Include these separately in the attempt report. */
export function unchangedDiscoveryErrors(before:Observation,after:Observation) {
  const prior=new Map(before.rows.filter(r=>fault(r.outcome)).map(r=>[r.path,faultSignature(r)]));
  const faults=after.rows.filter(r=>same(prior.get(r.path),faultSignature(r))).map(({path,outcome})=>({path,outcome}));
  const old=failedReplays(before),now=failedReplays(after);
  const invalid=new Map(before.queries.filter(q=>q.diagnosticInvalid && !fault(q.verdict)).map(q=>[q.path,q]));
  for(const q of after.queries) if(q.diagnosticInvalid && !fault(q.verdict) && q.verdict===invalid.get(q.path)?.verdict && q.reason===invalid.get(q.path)?.reason && old.has(q.path) && same(old.get(q.path),now.get(q.path))) faults.push({path:q.path,outcome:'DIAGNOSTIC_ERROR'});
  return faults;
}
function discoveryRegressions(w:Witness,before:Observation,after:Observation) {
  const interactive=w.cohort==='fstar-build', bs=indexed(before,interactive), as=indexed(after,interactive);
  const oldReplays=failedReplays(before),newReplays=failedReplays(after);
  check(bs.size===as.size,'Changed discovery case membership');
  for(const [path,b] of bs) {
    const a=as.get(path);
    check(a && a.queries.length===b.queries.length,`Missing case or changed query sequence: ${path}`);
    check(!fault(a.outcome) || same(faultSignature(b),faultSignature(a)),`New or changed ${a.outcome} on ${path}`);
    for(const [i,x] of b.queries.entries()) {
      const y=a.queries[i]!, label=`${path} check ${x.checkIndex}`;
      check(x.inputSha256===y.inputSha256 && x.unsatOrdinal===y.unsatOrdinal,`Changed input or UNSAT callback: ${label}`);
      check(!newFault(x.verdict,y.verdict),`New ${y.verdict}: ${label}`);
      if(y.diagnosticInvalid) {
        const sameReplay=!interactive && oldReplays.has(path) && same(oldReplays.get(path),newReplays.get(path));
        check(x.diagnosticInvalid && !y.eligible && x.verdict===y.verdict && x.pending===y.pending && x.observedVerdict===y.observedVerdict && x.reason===y.reason && (fault(y.verdict) || sameReplay) && b.outcome===a.outcome,`Invalid callback or diagnostic replay: ${label}`);
        continue;
      }
      const loss=x.verdict==='ACCEPT' ? y.verdict!=='ACCEPT'
        : partial.test(x.verdict) ? y.verdict!=='ACCEPT' && (!partial.test(y.verdict) || proofCount(y)>proofCount(x))
        : x.verdict==='REJECT' ? y.verdict!=='REJECT' && y.verdict!=='ACCEPT' && !partial.test(y.verdict)
        : x.verdict==='SAT' ? y.verdict!=='SAT' : false;
      check(!loss,`${label} regressed: ${x.verdict} -> ${y.verdict}`);
    }
  }
}
export function checkNativeImprovement(w:Witness,before:Observation,after:Observation) {
  witnessIdentity(w);
    discoveryRegressions(w,before,after);
    const b=selected(w,before), a=selected(w,after);
    check(b.eligible && b.verdict===w.verdict,'Witness is no longer an eligible measured proof gap');
    if(b.verdict==='REJECT') {
      check(b.stage==='proof-entry' && b.stage===w.ruleOrStage && b.representative===w.representative && w.shapeOrRepresentative===b.representative && w.familyCount===1 && w.pending===0,'Wrong REJECT stage or proof entry');
      check(a.verdict==='ACCEPT' && a.pending===0,'Selected REJECT did not become ACCEPT');
    } else {
      completeFamilies(b); const f=selectFamily(w,b);
      check(f?.representative && f.representative===w.representative && f.count===w.familyCount && w.pending===b.pending,'Wrong selected rule/shape or pending bound');
      const v=bound(w,a); check(v.pending<w.pending && v.family<w.familyCount,'Selected query needs strictly fewer total and selected rule/shape obligations');
    }
}
export function targetFailure(w:Witness,before:Observation,after:Observation,controlBefore:Analysis,controlAfter:Analysis):string|null {
  try {
    witnessIdentity(w); sealed(before); sealed(after);
    check(before.selectionHash===after.selectionHash && before.discoveryVersion===after.discoveryVersion,'Discovery selection/mode/version changed');
    check(controlBefore.sha===controlAfter.sha && before.evaluator===after.evaluator,'Unpaired target evaluations');
    for(const [a,o] of [[controlBefore,before],[controlAfter,after]] as const) {
      const problem=prCandidateFailure(a); check(!problem,problem??'Invalid control');
      check(uint(a.assumed) && o.control===a.evidenceSha256 && o.tree===a.tree && o.evaluator===a.evaluator,'Discovery/control evidence mismatch');
    }
    const {reasons}=controlRegressions(controlBefore,controlAfter); check(!reasons.length,reasons.join('; '));
    for(const [path,b] of Object.entries(controlBefore.cases)) {
      const a=controlAfter.cases[path]!.outcome;
      check((b.outcome!=='PARTIAL' || uint(b.pending) && b.pending>0) && (a!=='PARTIAL' || (controlAfter.cases[path]!.pending??0)>0 && uint(controlAfter.cases[path]!.pending)),`Missing PARTIAL count in control: ${path}`);
      check(!newFault(b.outcome,a) && !(b.outcome==='REJECT' && (a==='SAT'||unknown(a))) && !(b.outcome==='SAT' && a!=='SAT'),`New inconclusive or changed solver result in control: ${path}`);
    }
    checkNativeImprovement(w,before,after);
    return null;
  } catch(e) { return e instanceof Error ? e.message : String(e); }
}

const fileHash=(name:string)=>digest(evidenceBytes(name));
const privateDir=(name:string)=>check((ownedDirectory(name,true).mode & 0o077)===0,'Nonprivate witness store');
function addDir(name:string) {
  privateDir(dirname(name));
  if(!lstatSync(name,{throwIfNoEntry:false})) {
    mkdirSync(name,{mode:0o700});
    const fd=openSync(dirname(name),constants.O_DIRECTORY|constants.O_NOFOLLOW); try { fsyncSync(fd); } finally { closeSync(fd); }
  }
  privateDir(name);
}
function store(path:string,bytes:Buffer) {
  if(lstatSync(path,{throwIfNoEntry:false})) check(evidenceBytes(path).equals(bytes),'Changed immutable promoted evidence');
  else saveEvidence(path,bytes,true);
}
const bytesOf=(o:unknown)=>Buffer.from(JSON.stringify(o)+'\n');
const caseDir=(p:Paths,w:Witness)=>join(p.state,'promoted-inputs',w.inputSha256);
const round=(p:Paths,n:number)=>join(p.state,'runs',String(n));
type Entry={iteration:number;w:Witness;bound:PromotedBound;head:string;tree:string;sourceSha:string;corpusCommit:string;seed:string;selectionHash:string;receiptHash:string;manifestSha256:string|null};
export type PromotedLedger={digest:string;entries:Entry[]};
function confirmed(p:Paths,n:number,w:Witness) {
  const dir=round(p,n), verdict=json(join(dir,'round-verdict.json')), basisBytes=evidenceBytes(join(dir,'basis.json')), basis=JSON.parse(basisBytes.toString()), receiptBytes=evidenceBytes(join(dir,'publication','receipt.json')), r=JSON.parse(receiptBytes.toString());
  check(verdict.iteration===n && verdict.outcome==='published' && verdict.targetId===w.id && r.iteration===n && r.version===2 && r.pr===null && r.branch===branchName && r.kind==='regression-target' && oid(r.publicCommit)===verdict.head && r.basisHash===digest(basisBytes),'No confirmed fork publication for selected witness');
  const result=json(join(dir,'result.json'));
  check(result.iteration===n && result.ok===true && result.accepted_change===1 && result.commit===oid(r.privateCommit),'Receipt does not name this accepted private decision');
  check(basis.kind==='regression-target' && basis.iteration===n && basis.ordinal===verdict.ordinal && basis.id===w.id && basis.cohort===w.cohort && basis.inputSha256===w.inputSha256 && basis.checkIndex===w.checkIndex && basis.unsatOrdinal===w.unsatOrdinal && hex(basis.selectionHash) && hex(r.afterDiscoveryHash),'Stale or changed published target basis');
  const offer=evidenceBytes(join(dir,'discovery','offer.json'));
  check(digest(offer)===basis.offerHash && JSON.parse(offer.toString()).offered.some((v:Witness)=>same(v,w)),'Published witness differs from sealed offer');
  return {r,basis,receiptHash:digest(receiptBytes)};
}
function checkRetainedInput(p:Paths,n:number,e:Omit<Entry,'receiptHash'>) {
  const bytes=evidenceBytes(join(round(p,n),'discovery','selection.json'));
  check(digest(bytes)===e.selectionHash,'Changed promoted selection');
  const s:Selection=JSON.parse(bytes.toString());
  check(s.corpusCommit===oid(e.corpusCommit) && s.seed===e.seed && s.cohort===e.w.cohort && s.cases.some(c=>c.path===e.w.path && c.sha256===e.w.inputSha256) && (e.manifestSha256===null)===(s.manifest===null),'Unbound promoted input');
  const root=caseDir(p,e.w); privateDir(root);
  check(fileHash(join(root,'case.smt2'))===e.w.inputSha256,'Changed promoted case bytes');
  if(e.manifestSha256!==null) check(hex(e.manifestSha256) && fileHash(join(root,`${e.manifestSha256}.json`))===e.manifestSha256,'Changed promoted replay manifest');
}
function checkEntry(p:Paths,n:number,e:Entry) {
  witnessIdentity(e.w); const {r,basis,receiptHash}=confirmed(p,n,e.w);
  check(e.iteration===n && e.head===r.publicCommit && e.tree===oid(r.tree) && e.receiptHash===receiptHash && e.seed===basis.seed && e.selectionHash===basis.selectionHash && same(e.bound,r.promotedBound) && uint(e.bound.pending) && uint(e.bound.family) && e.bound.family<=e.bound.pending,'Changed promoted witness or bound');
  checkRetainedInput(p,n,e);
  const dir=round(p,n);
  const out=r.afterOut, pair=typeof out==='string' && relative(join(dir,'publication'),out);
  check(uint(basis.k) && basis.k>0 && (out===join(dir,'attempts',String(basis.k),'after') || typeof pair==='string' && /^pair-[a-zA-Z0-9]+\/after$/.test(pair) && out===join(dir,'publication',pair)),'Unbound certified promoted build');
  const inv=evidenceBytes(join(out,'evidence.json')), build=evidenceBytes(join(out,'build.json'));
  check(digest(inv)===r.afterHash && JSON.parse(inv.toString())['build.json']===digest(build) && JSON.parse(build.toString()).source_sha===oid(e.sourceSha),'Changed certified checker source');
  return basis.priorLedgerHash;
}
function retainInput(p:Paths,f:Frozen,w:Witness) {
  const root=caseDir(p,w); addDir(dirname(root)); addDir(root);
  const input=evidenceBytes(join(f.selection.root,w.path)); check(digest(input)===w.inputSha256,'Published case bytes changed'); store(join(root,'case.smt2'),input);
  let manifestSha256:string|null=null;
  if(f.selection.manifest!==null) {
    const bytes=evidenceBytes(f.selection.manifest); check(digest(bytes)===f.selection.manifestSha256,'Changed source manifest');
    const m=JSON.parse(bytes.toString()), path=relative(f.selection.corpusPath,w.path), c=m.cases.find((e:{path:string})=>e.path===path);
    check(c?.sha256===w.inputSha256 && typeof c.logic==='string','Missing promoted source manifest entry');
    const key=Array.isArray(m.archives)?'archives':'generators', sources=m[key].filter((v:{logic:string})=>v.logic===c.logic);
    check(sources.length===1,'Ambiguous promoted manifest source');
    const subset=bytesOf({schema_version:1,source:m.source,seed:m.seed,selection:`Retained case from manifest ${f.selection.manifestSha256}`,per_logic:{[c.logic]:1},[key]:sources,cases:[{...c,path:'case.smt2'}]});
    manifestSha256=digest(subset); store(join(root,`${manifestSha256}.json`),subset);
  }
  return manifestSha256;
}
/** Derive membership from dispositions, so removing one ledger file can never silently remove an obligation. */
export function promotedLedger(p:Paths,throughIteration:number):PromotedLedger {
  check(uint(throughIteration),'Invalid promotion cursor'); const entries:Entry[]=[];
  let head=digest(bytesOf([]));
  for(let n=1;n<=throughIteration;n++) {
    const dir=round(p,n), v=json(join(dir,'round-verdict.json')), path=join(dir,'promoted.json');
    check(v.iteration===n && ['published','exhausted','deferred','empty','obsolete'].includes(v.outcome) && (v.targetId===null || hex(v.targetId)),'Missing round disposition');
    const result=json(join(dir,'result.json')), published=v.outcome==='published';
    check(result.iteration===n && result.accepted_change===Number(published) && result.ok===published && (published || result.commit===null),'Disposition differs from recorded decision');
    const receipt=join(dir,'publication','receipt.json');
    if(v.outcome==='published') {
      const r=json(receipt); check(r.iteration===n && r.publicCommit===v.head && result.commit===oid(r.privateCommit) && (r.kind==='regression-target')===(v.targetId!==null),'Disposition disagrees with publication receipt');
    } else check(!lstatSync(receipt,{throwIfNoEntry:false}),'Publication receipt without published disposition');
    if(published && v.targetId!==null) {
      const e:Entry=json(path); check(checkEntry(p,n,e)===head,'Previous promoted ledger digest changed'); entries.push(e); head=digest(bytesOf([head,e]));
    } else check(!lstatSync(path,{throwIfNoEntry:false}),'Unconfirmed witness ledger entry');
  }
  return {entries,digest:head};
}

// These receipts attest only to a local commit. The fork ledger above never reads them.
type PrivatePromotion={kind:'private-regression-target';k:number;resultHash:string;entry:Omit<Entry,'receiptHash'>};
async function checkPrivatePromotion(p:Paths,n:number,r:PrivatePromotion,head:string,parent:string,signal?:AbortSignal) {
  const dir=round(p,n), e=r.entry; witnessIdentity(e.w);
  check(isPrivateCampaign(p) && r.kind==='private-regression-target' && uint(r.k) && r.k>=1 && r.k<=99 &&
    e.iteration===n && e.head===oid(head),'Unbound private promotion');
  const attempt=join(dir,'attempts',String(r.k)), resultBytes=evidenceBytes(join(attempt,'result.json'));
  const {checksum,...result}=JSON.parse(resultBytes.toString()), request=json(join(attempt,'request.json')), b=request.binding;
  check(r.resultHash===digest(resultBytes) && checksum===digest(JSON.stringify(result)) && result.policyValid===true && result.status==='verified' &&
    request.k===r.k && b.iteration===n && b.targetId===e.w.id && b.P===parent && b.P===result.parent && b.selectionHash===e.selectionHash &&
    result.k===r.k && result.tree===e.tree && result.requestHash===fileHash(join(attempt,'request.json')) &&
    result.patchHash===fileHash(join(attempt,'attempt.patch')) && b.offerHash===fileHash(join(dir,'discovery','offer.json')) &&
    json(join(dir,'discovery','offer.json')).offered.some((w:Witness)=>same(w,e.w)), 'Private commit lacks the verified target attempt');
  const ancestry=await must(['/usr/bin/git','--no-optional-locks','show','-s','--format=%P%n%T',oid(head)],{cwd:p.repo,signal});
  check(ancestry.trimEnd()===`${oid(b.P)}\n${oid(e.tree)}`,'Wrong local commit parent or promoted tree');
  const path=join(attempt,'discovery-after','inventory.json'), data=evidenceBytes(path), after=JSON.parse(data.toString()) as Observation;
  sealed(after);
  check(result.artifacts['discovery-after/inventory.json']===result.report.afterDiscoveryHash && result.report.afterDiscoveryHash===digest(data) &&
    after.tree===e.tree && after.sourceSha===e.sourceSha && after.evaluator===b.evaluator && after.selectionHash===e.selectionHash &&
    result.afterOut===join(attempt,'after') && after.control===fileHash(join(result.afterOut,'evidence.json')) &&
    same(e.bound,promotedBound(e.w,after)), 'Changed private target improvement evidence');
  checkRetainedInput(p,n,e);
  return result.report.priorLedgerHash;
}

export async function retainPrivatePromotion(p:Paths,f:Frozen,w:Witness,a:TargetAttempt,result:TargetResult,head:string,signal:AbortSignal) {
  const n=f.header.iteration, dir=round(p,n);
  check(isPrivateCampaign(p) && current(p)===n && json(join(p.state,'.pulse-local.json')).tip===oid(head) &&
    f.dir===join(dir,'discovery') && a.dir===join(dir,'attempts',String(a.k)) && a.binding.targetId===w.id &&
    a.binding.P===f.header.P && result.status==='verified' && result.policyValid && a.k===result.k,'No private verified promotion');
  const after:Observation=json(join(a.dir,'discovery-after','inventory.json')); sealed(after);
  const r:PrivatePromotion={kind:'private-regression-target',k:a.k,resultHash:fileHash(join(a.dir,'result.json')),entry:{
    iteration:n,w,bound:promotedBound(w,after),head,tree:result.tree,sourceSha:after.sourceSha,corpusCommit:f.selection.corpusCommit,
    seed:f.selection.seed,selectionHash:f.selectionHash,manifestSha256:retainInput(p,f,w)}};
  await checkPrivatePromotion(p,n,r,head,f.header.P,signal);
  seal(join(dir,'private-promotion.json'),r);
}

export async function verificationLedger(p:Paths,n:number,signal?:AbortSignal,expectedOrdinal?:number):Promise<PromotedLedger> {
  if(!isPrivateCampaign(p)) return promotedLedger(p,n);
  check(n===current(p)-1 && uint(n),'Wrong private verification cursor');
  const marker=json(join(p.state,'.pulse-local.json')),seed=oid(marker.base);
  check(p.base===seed,'Private verification requires its original immutable seed');
  const entries:Entry[]=[]; let chain=digest(bytesOf([])),lastHead=seed,ordinal=0;
  for(let i=1;i<=n;i++) {
    const dir=round(p,i), v=json(join(dir,'round-verdict.json')), result=json(join(dir,'result.json')), path=join(dir,'private-promotion.json');
    const accepted=v.outcome==='verified', scanned=!!lstatSync(join(dir,'discovery','round.json'),{throwIfNoEntry:false});
    check(v.iteration===i && (accepted || ['empty','deferred','exhausted'].includes(v.outcome)) &&
      (scanned ? uint(v.ordinal) : v.ordinal===null && v.targetId===null) && (v.targetId===null || hex(v.targetId)) &&
      !lstatSync(join(dir,'publication'),{throwIfNoEntry:false}) && !lstatSync(join(dir,'promoted.json'),{throwIfNoEntry:false}) &&
      result.iteration===i && result.ok===accepted && result.accepted_change===Number(accepted) && result.commit===(accepted?oid(v.head):null),
      'Invalid private round disposition or public effects');
    if(scanned) {
      const h=json(join(dir,'discovery','round.json')), slot=roundSlot(seed,ordinal++);
      check(h.P===lastHead && h.iteration===i && v.ordinal===slot.ordinal && h.ordinal===slot.ordinal && h.seed===slot.seed && h.cohort===slot.cohort,'Noncontiguous private discovery history');
    }
    if(accepted && scanned) {
      const bytes=evidenceBytes(path), r:PrivatePromotion=JSON.parse(bytes.toString());
      check(v.targetId===r.entry.w.id && await checkPrivatePromotion(p,i,r,v.head,lastHead,signal)===chain,'Stale or missing prior private witness');
      const e={...r.entry,receiptHash:digest(bytes)}; entries.push(e); chain=digest(bytesOf([chain,e]));
    } else check(!lstatSync(path,{throwIfNoEntry:false}),'Unconfirmed private witness receipt');
    if(accepted && !scanned) {
      const parents=await must(['/usr/bin/git','show','-s','--format=%P',oid(v.head)],{cwd:p.repo,signal});
      check(parents.trimEnd()===lastHead,'Discontinuous private promotion history');
    } else if(!accepted) check(v.head===lastHead,'Private tip advanced without acceptance');
    lastHead=oid(v.head);
  }
  check(marker.tip===lastHead,'Private tip differs from recorded verification history');
  check(expectedOrdinal===undefined || expectedOrdinal===ordinal,'Wrong next private discovery ordinal');
  return {entries,digest:chain};
}

/** A promoted input is checked as a complete file/session, at its original limits, not resampled with its former cohort. */
export async function verifyPromoted(p:Paths,ledger:PromotedLedger,out:string,control:Analysis,dest:string,collection:Parameters<typeof withCollectionRunner>[0],recorder:Parameters<typeof withCollectionRunner>[1],signal?:AbortSignal,trace?:Parameters<typeof withCollectionRunner>[4]) {
  const n=current(p), disk=await verificationLedger(p,n-1,signal); check(same(ledger,disk),'Changed prior promoted ledger');
  check(p.reviewedUpstream && hex(control.evidenceSha256) && prCandidateFailure(control)===null && fileHash(join(out,'evidence.json'))===control.evidenceSha256,'Promoted regressions require a verified control');
  const build=json(join(out,'build.json')), inv=json(join(out,'evidence.json')), checker=evaluationPaths(p,out).checker;
  check(inv['build.json']===fileHash(join(out,'build.json')) && inv['checker/checker']===build.checker_sha256 && fileHash(checker)===build.checker_sha256 && build.exit_code===0 && build.tree===control.tree && build.sha===control.sha && build.evaluator===control.evaluator,'Wrong promoted-witness checker');
  const source=oid(build.source_sha), assets=join(dirname(p.repo),'pulse-discovery-assets'), results:{id:string;iteration:number;report:string;failure:string|null}[]=[];
  privateDir(dirname(dest)); mkdirSync(dest,{mode:0o700});
  return withCollectionRunner(collection,recorder,p.worktree,async run=>{
    const version=ledger.entries.length?await discoveryVersion(p,run,signal):null, measured=new Map<string,{o:Observation;hash:string}>();
    for(const e of ledger.entries) {
      const w=e.w, key=digest(JSON.stringify([w.cohort,w.inputSha256,e.corpusCommit,e.manifestSha256]));
      let m=measured.get(key);
      if(!m) {
        signal?.throwIfAborted(); const dir=join(dest,key), root=caseDir(p,w), report=join(dir,'report'); mkdirSync(dir,{mode:0o700}); mkdirSync(report,{mode:0o700});
        const s:Selection={cohort:w.cohort,seed:e.seed,root,corpusPath:'.',corpusCommit:e.corpusCommit,manifest:e.manifestSha256 && join(root,`${e.manifestSha256}.json`),manifestSha256:e.manifestSha256,cases:[{path:'case.smt2',sha256:w.inputSha256}],identity:version};
        const selection=join(dir,'selection.json'); seal(selection,s);
        const python=join(assets,'venv','bin','python'); check(realpathSync.native(python)==='/usr/bin/python3.12','Wrong verifier Python');
        const isolated=['/usr/bin/env','-i','PATH=/usr/bin:/bin','HOME=/nonexistent','LC_ALL=C',`SOURCE_SHA=${source}`,`PULSE_CHECKER_TOOLS=${join(assets,'tools')}`,`PULSE_CHECKER_JOBS=${Math.min(64,availableParallelism())}`,python,'-I','-B','-S'];
        const adapter=async(args:string[],log:string)=>{
          const r=await run([...isolated,join(assets,'bench','scripts','run_pulse_checker_parallel.py'),...args],{cwd:dir,log:join(dir,log),signal});
          signal?.throwIfAborted(); check(r.code===0||r.code===1,`Interrupted promoted case ${log}: ${r.code}`); return r.code;
        };
        const args=runArgs(s,checker,report); args[args.indexOf('--expected-cases')+1]='1';
        const scored=await adapter(args,'run.log'); let diagnose:number|null=null;
        const row=JSON.parse(evidenceBytes(join(report,'results.jsonl')).toString()); check(row.path==='case.smt2','Unbound promoted replay input');
        if(w.cohort!=='fstar-build' && ['PARTIAL','REJECT'].includes(row.outcome)) diagnose=await adapter(['diagnose','--readable','--checker',checker,'--corpus',root,'--output',report,'--total-timeout-seconds','900'],'diagnose.log');
        seal(join(report,'exits.json'),{run:scored,diagnose});
        const norm=await run([...isolated,join(import.meta.dir,'discovery-observe.py'),'--assets',assets,'--selection',selection,'--report',report,'--checker',checker,'--source-sha',source],{cwd:dir,signal});
        signal?.throwIfAborted(); check(norm.code===0,`Invalid promoted native evidence: ${(norm.stderr||norm.stdout).slice(-1600)}`);
        const o:Observation=JSON.parse(norm.stdout); check(o.complete && o.attempted===1 && o.sourceSha===source && o.checkerSha256===build.checker_sha256,'Wrong promoted build/observation');
        const inventory={selection:fileHash(selection),version,control:control.evidenceSha256,observation:o,run:fileHash(join(dir,'run.log')),diagnose:diagnose!==null?fileHash(join(dir,'diagnose.log')):null};
        seal(join(dir,'inventory.json'),inventory); m={o,hash:digest(bytesOf(inventory))}; measured.set(key,m);
      }
      const failure=promotedFailure(w,e.bound,m.o); results.push({id:w.id,iteration:e.iteration,report:m.hash,failure});
    }
    signal?.throwIfAborted(); check(same(ledger,await verificationLedger(p,n-1,signal)),'Promoted witnesses changed during verification');
    const evidence={ledgerHash:ledger.digest,tree:control.tree,control:control.evidenceSha256,source,version,results}; seal(join(dest,'inventory.json'),evidence);
    return {ledgerHash:ledger.digest,evidenceHash:digest(bytesOf(evidence)),failure:results.find(r=>r.failure)?.failure??null};
  },trace);
}
export function promotedFailure(w:Witness,limit:PromotedBound,o:Observation):string|null {
  try {
    witnessIdentity(w); const row=indexed(o,w.cohort==='fstar-build').get('case.smt2');
    check(uint(limit.pending) && uint(limit.family) && limit.family<=limit.pending,'Invalid retained pending bound');
    check(o.rows.length===1 && row && !fault(row.outcome) && !row.queries.some(q=>q.diagnosticInvalid),'Invalid or incomplete promoted session');
    const v=bound(w,selected(w,o,'case.smt2'));
    check(v.pending<=limit.pending && v.family<=limit.family,`pending ${v.pending}/${v.family} exceeds ${limit.pending}/${limit.family}`);
    return null;
  } catch(e) { return `Promoted witness ${w.id}: ${e instanceof Error?e.message:String(e)}`; }
}
