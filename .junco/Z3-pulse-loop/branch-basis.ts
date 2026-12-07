import { basename, dirname, join } from 'node:path';
import { isDeepStrictEqual as same } from 'node:util';
import { beforeScan, rotation, type Cohort,type Frozen,type Witness } from './discovery.ts';
import { check, digest, oid, type Parent } from './publication.ts';
import { evidenceBytes, type Paths } from './state.ts';
import { readProposal } from './target.ts';

const hex=(s:unknown):s is string=>typeof s==='string' && /^[0-9a-f]{64}$/.test(s);
const hash=(p:string)=>digest(evidenceBytes(p));
const read=(p:string)=>JSON.parse(evidenceBytes(p).toString());
const root=(p:Paths,n:number)=>join(p.state,'runs',String(n));
const parentOf=({H,M,P}:Parent):Parent=>({H,M,P});
const equalKeys=(v:object,k:string[])=>same(Object.keys(v).sort(),[...k].sort());
const common='iteration H M P evaluator beforeOut afterOut beforeHash afterHash patch patchHash tree k resultHash kind'.split(' ');
type Common=Parent & {iteration:number;evaluator:string;beforeOut:string;afterOut:string;beforeHash:string;afterHash:string;patch:string;patchHash:string;tree:string;k:number;resultHash:string};
export type BuildRepairBasis=Common & {kind:'build-repair';failedOut:string;verifiedAttempt:string;failedBuildHash:string;file:string;name:string;line:number;diagnostic:string};
export type RegressionTargetBasis=Common & {kind:'regression-target';id:string;hook:string;ordinal:number;cohort:Cohort;seed:string;inputSha256:string;checkIndex:number;unsatOrdinal:number;offerHash:string;selectionHash:string;beforeDiscoveryHash:string;afterDiscoveryHash:string;priorLedgerHash:string;discoveryVersion:string};
export type BranchBasis=BuildRepairBasis|RegressionTargetBasis;
function targetData(p:Paths,b:RegressionTargetBasis) {
  const dir=join(root(p,b.iteration),'discovery'),header=read(join(dir,'round.json')),selection=read(join(dir,'selection.json'));
  const f:Frozen={dir,header,selection,selectionHash:b.selectionHash}, offer=read(join(dir,'offer.json')),assignment=read(join(dir,'assignment.json'));
  const a=dirname(b.afterOut),grant=read(join(a,'request.json')),request=grant.binding,result=read(join(a,'result.json'));
  const {checksum,...value}=result,returned=read(join(dir,'generator-return.json')),admission=read(join(dir,'generator.json'));
  check(checksum===digest(JSON.stringify(value)) && grant.kind==='regression-target' && same(read(join(dir,'selection.seal.json')),{round:hash(join(dir,'round.json')),selection:b.selectionHash}) &&
    same(read(join(a,'capture.json')),{requestHash:result.requestHash,parent:b.P,tree:b.tree,patchHash:b.patchHash,files:result.files}) && result.authorReportHash===hash(join(a,'author-report.txt')) &&
    assignment.returnHash===hash(join(dir,'generator-return.json')) && admission.offerHash===b.offerHash && returned.offerHash===b.offerHash && returned.taskId===admission.task.taskId &&
    same(readProposal(returned.value,offer),{proposal:assignment.proposal}),'Target result, capture or settled proposal changed');
  const w:Witness|undefined=offer.offered.find((o:Witness)=>o.id===b.id);
  check(b.ordinal===header.ordinal && b.cohort===header.cohort && b.seed===header.seed && b.iteration===header.iteration && same(parentOf(header),parentOf(b)) &&
    header.evaluator===b.evaluator && header.discoveryVersion===b.discoveryVersion && offer.tree===header.tree && offer.discoveryVersion===b.discoveryVersion &&
    hash(join(dir,'selection.json'))===b.selectionHash && hash(join(dir,'offer.json'))===b.offerHash && offer.selectionHash===b.selectionHash &&
    hash(join(beforeScan(f),'inventory.json'))===b.beforeDiscoveryHash && offer.beforeHash===b.beforeDiscoveryHash &&
    hash(join(a,'discovery-after','inventory.json'))===b.afterDiscoveryHash && assignment.offerHash===b.offerHash && assignment.proposal.id===b.id && assignment.proposal.hook===b.hook &&
    assignment.task.taskId===request.taskId && grant.k===b.k && grant.assignmentHash===hash(join(dir,'assignment.json')) && request.targetId===b.id && request.hook===b.hook && request.offerHash===b.offerHash && request.selectionHash===b.selectionHash &&
    same(parentOf(request),parentOf(b)) && request.iteration===b.iteration && request.evaluator===b.evaluator && request.discoveryVersion===b.discoveryVersion &&
    w && w.inputSha256===b.inputSha256 && w.checkIndex===b.checkIndex && w.unsatOrdinal===b.unsatOrdinal && w.cohort===b.cohort &&
    result.status==='verified' && result.policyValid===true && result.k===b.k && result.afterOut===b.afterOut && result.parent===b.P && result.tree===b.tree &&
    result.patchHash===b.patchHash && result.requestHash===hash(join(a,'request.json')) && result.report?.priorLedgerHash===b.priorLedgerHash &&
    result.report?.priorEvidenceHash===hash(join(a,'prior-witnesses','inventory.json')),'Target basis, selection, grant or result changed');
  return {f,w,offer,assignment};
}
function validateBasis(p:Paths,n:number,b:BranchBasis) {
  const repair=b.kind==='build-repair';
  check((repair || b.kind==='regression-target') && equalKeys(b,[...common,...(repair?'failedOut verifiedAttempt failedBuildHash file name line diagnostic':'id hook ordinal cohort seed inputSha256 checkIndex unsatOrdinal offerHash selectionHash beforeDiscoveryHash afterDiscoveryHash priorLedgerHash discoveryVersion').split(' ')]) &&
    b.iteration===n && Number.isSafeInteger(n) && n>0 && Number.isSafeInteger(b.k) && b.k>0 && b.k<=99 && [b.H,b.M,b.P,b.tree].every(s=>typeof s==='string' && oid(s)) &&
    [b.evaluator,b.patchHash,b.beforeHash,b.afterHash,b.resultHash].every(hex) && dirname(b.beforeOut)===join(p.state,'baseline',b.P,b.evaluator) && /^attempt-[a-zA-Z0-9]+$/.test(basename(b.beforeOut)), 'Malformed branch basis');
  const d=dirname(b.afterOut);
  if(repair) check(dirname(d)===join(p.state,'proof-recovery',b.H,b.M,b.P,'direct-edit') && (basename(d)===b.evaluator || basename(d).startsWith(b.evaluator+'-') && hex(basename(d).slice(65))),'Repair path outside its reservation');
  else check(d===join(root(p,n),'attempts',String(b.k)),'Target path outside admitted attempt');
  check(basename(b.afterOut)==='after' && b.patch===join(d,'attempt.patch') && hash(b.patch)===b.patchHash && hash(join(d,'result.json'))===b.resultHash &&
    hash(join(b.beforeOut,repair?'failed-build.json':'evidence.json'))===b.beforeHash && hash(join(b.afterOut,'evidence.json'))===b.afterHash,'Wrong retained patch, control or attempt result');
  if(repair) {
    const request=read(join(d,'request.json')),result=read(join(d,'result.json'));
    check(b.failedOut===b.beforeOut && b.verifiedAttempt===d && b.failedBuildHash===hash(join(b.failedOut,'build.json')) && request.pr===null && result.pr===null &&
      request.out===b.beforeOut && request.dir===d && request.file===b.file && request.name===b.name && request.line===b.line && request.diagnostic===b.diagnostic &&
      request.evaluator===b.evaluator && same(parentOf(request),parentOf(b)) && result.out===b.afterOut && result.patch===b.patch && result.patchSha256===b.patchHash &&
      result.evaluator===b.evaluator && same(parentOf(result),parentOf(b)) && result.status==='verified' && result.ciPass===true && result.tested===242 && result.tree===b.tree && result.evidenceSha256===b.afterHash &&
      result.buildSha256===hash(join(b.afterOut,'build.json')),'Unbound recovery authority');
  } else {
    check([b.id,b.inputSha256,b.offerHash,b.selectionHash,b.beforeDiscoveryHash,b.afterDiscoveryHash,b.priorLedgerHash,b.discoveryVersion].every(hex) &&
      Number.isSafeInteger(b.ordinal) && b.ordinal>=0 && rotation[b.ordinal%6]===b.cohort,'Unbound regression attempt'); targetData(p,b);
  }
}
export function readBranchBasis(p:Paths,n:number,expectedHash?:string) {
  check(Number.isSafeInteger(n) && n>0,'Invalid branch basis iteration');
  const bytes=evidenceBytes(join(root(p,n),'basis.json')),hash=digest(bytes),basis:BranchBasis=JSON.parse(bytes.toString());
  check(expectedHash===undefined || expectedHash===hash,'Branch decision basis changed'); validateBasis(p,n,basis); return {basis,hash};
}
