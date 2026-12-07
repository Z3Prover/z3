// Monitor cards: the Junco panel renders a task-shaped payload (kind, taskId, text, spec, deps, history) as readable text.
import { randomUUID } from 'node:crypto';
import type { Witness } from './discovery.ts';
import type { Analysis } from './evaluation.ts';
import type { RepairSummary, TargetSummary } from './continuous-types.ts';
import type { Guidance, RoundNote } from './supervisor.ts';

export type History = readonly {readonly node:string;readonly desc:string;readonly handoff:string}[];
export type Card = {kind:string;taskId:string;text:string;spec:string;deps:string[];history:History};
export type ProofExamples = {
  proved:{path:string;checkIndex:number;unsatOrdinal:number;bytes:number;sha256:string;verification:string}[];
  open:({path:string;checkIndex:number;status:string}|{path:string;status:string;reason:string})[];
  openTotal:number;
};
export type Proofs = {cohort:string;ordinal:number;proved:number;attempted:number;selected:number;proofChecked:number;counts:Record<string,number>;
  seed:string;corpusCommit:string;solver:{version:string};artifactBytes:number;distinctProofs:number;examples:ProofExamples};

export const one=(s:string,n:number)=>{const t=s.replace(/\s+/g,' ').trim();return t.length<=n?t:t.slice(0,n-1)+'…';};
const tally=(c:Record<string,number>)=>Object.keys(c).sort().map(k=>`${k}=${c[k]}`).join(', ')||'none';
const id12=(s:string)=>s.slice(0,12);

export function card(kind:string,lines:string[],spec:string,history:History=[]):Card {
  const [first='',...rest]=lines, all=[one(first,110),...rest].join('\n');
  return {kind,taskId:randomUUID(),text:all.length>6000?all.slice(0,5990)+'\n[truncated]':all,spec,deps:[],history};
}

const proofSpec='Native Z3 proof terms for UNSAT regression queries. A separate Z3 process must return the same verdict. Not a Pulse ACCEPT.';
export function proofsCard(r:Proofs) {
  const {proved,open,openTotal}=r.examples;
  return card('proofs',[
    `${r.cohort} #${r.ordinal}: ${r.proved} proof terms from ${r.attempted} of ${r.selected} inputs, ${r.proofChecked} replay-checked`,
    `Outcomes: ${tally(r.counts)}`,`Seed: ${r.seed}`,`Inputs at: ${r.corpusCommit}`,`Solver: ${r.solver.version}`,
    `Stored: ${r.artifactBytes} bytes, ${r.distinctProofs} distinct terms, ledger certificates/${r.ordinal}/work/cases.jsonl`,
    ...(proved.length?['',`Proved (first ${proved.length} of ${r.proved}):`,
      ...proved.map(q=>`  ${q.path} · check ${q.checkIndex} · UNSAT #${q.unsatOrdinal} · ${q.bytes} B · ${id12(q.sha256)} · ${q.verification}`)]:[]),
    ...(open.length?['',`Not proved (first ${open.length} of ${openTotal}):`,
      ...open.map(q=>'checkIndex' in q?`  ${q.path} · check ${q.checkIndex} · ${q.status}`:`  ${q.path} · ${q.status}: ${one(q.reason,160)}`)]:[]),
  ],proofSpec);
}
export const solverCard=(s:{source:string;version:string})=>card('proofs',[`Solver built from ${id12(s.source)}: ${s.version}`],proofSpec);

const baselineSpec='Strict build of the checker dependency closure and the 242-case control.';
export type BuildFailure={file:string;line:number;name:string;diagnostic:string};
export function baselineCard(iteration:number,head:string,a:Analysis,failure?:BuildFailure) {
  if(failure) return card('checker',[`Baseline red at ${id12(head)} (round ${iteration}): ${one(failure.diagnostic,60)}`,
    `File: ${failure.file}:${failure.line}`,`Declaration: ${failure.name}`,`Diagnostic: ${failure.diagnostic}`],baselineSpec);
  const top=[...a.families].sort((x,y)=>y.pending-x.pending).slice(0,8);
  return card('checker',[`Baseline green at ${id12(head)} (round ${iteration}): ${a.tested} control cases, ${a.pending} pending obligations`,
    `Outcomes: ${tally(a.counts)}`,...(top.length?['Top pending families:',...top.map(f=>`  ${f.rule} ×${f.pending} — ${one(f.shape,100)}`)]:[])],baselineSpec);
}

const witnessRows=(w:Witness,i:number)=>[` ${i+1}. ${id12(w.id)} ${w.verdict} · ${w.ruleOrStage} ×${w.familyCount} · pending ${w.pending}`,
  `    ${w.path} · check ${w.checkIndex} · UNSAT #${w.unsatOrdinal} · sha256 ${id12(w.inputSha256)}`,`    ${one(w.representative,240)}`];
export function targetsCard(s:TargetSummary) {
  return card('target',[`${s.cohort} #${s.ordinal}: ${s.offered.length} of ${s.eligible} measured checker gaps offered`,
    `Scan: ${s.attempted} inputs — ${tally(s.counts)}`,`Queries: ${tally(s.queryCounts)}`,
    `Edit sites: ${s.hooks.join(', ') || 'none match this upstream revision'}`,'',...s.offered.flatMap(witnessRows)],
    'Checker gaps measured on a frozen regression cohort. Each is a PARTIAL or REJECT verdict for one UNSAT query.');
}
export function selectedCard(s:TargetSummary,history:History=[]) {
  const c=s.selected!, w=c.witness;
  return card('target',[`Target ${id12(w.id)} → ProofAuthor attempt ${s.attempt}: ${w.verdict} on ${one(w.path,50)} check ${w.checkIndex}`,
    `Rule/stage: ${w.ruleOrStage} ×${w.familyCount}; total pending ${w.pending}`,
    `Edit site: ${c.hook} in ${c.module}; tests ${c.tests.join(', ')}`,
    `Proposed rule: ${c.obligation}`,`Should match: ${c.positive}`,`Must not match: ${c.negative}`,
    `Goal: ${w.verdict==='REJECT'?'REJECT → ACCEPT':`ACCEPT, or fewer than ${w.pending} pending and fewer than ${w.familyCount} of this rule/shape`}; all 242 control cases preserved`,
    `Evidence: ${one(w.representative,600)}`,...(s.last?[`Previous attempt ${s.last.status}: ${one(s.last.reason,300)}`]:[])],
    'ProofAuthor implements a guarded rule for this measured gap; the host rebuilds and re-measures it.',history);
}
export function repairCard(s:RepairSummary,history:History=[]) {
  return card('repair',[`Repair ${s.name} → ProofAuthor attempt ${s.attempt}: ${one(s.diagnostic,50)}`,
    `File: ${s.file}:${s.line}`,`Diagnostic: ${s.diagnostic}`,...(s.last?[`Previous attempt ${s.last.status}: ${one(s.last.reason,300)}`]:[])],
    'ProofAuthor repairs the failing strict F* build; the host rebuilds the checker and reruns the control.',history);
}
export const verdictCard=(kind:string,iteration:number,outcome:string,reason:string,head:string,extra:string[])=>
  card(kind,[`Round ${iteration} ${outcome}: ${one(reason,80)}`,`Reason: ${reason}`,`Head: ${head}`,...extra],'Host verdict for one checker round.');
export const errorCard=(lane:string,reason:string)=>
  card(lane==='certificates'?'proofs':'checker',[`${lane} error: ${one(reason.split('\n')[0]!,90)}`,reason],'Host-side failure in this lane.');
/** What a lane is doing now. Record re-issues one per lane with every result so both stay in Running. */
export const laneCard=(lane:string,text:string)=>card(lane==='certificates'?'proofs':'checker',text.split('\n'),'What this lane is doing now. Re-issued with every result.');
export const startedCard=(iteration:number,assigned:Card,spec='Host verification of a ProofAuthor answer: strict checker rebuild, re-measure of the assignment, then the 242-case control.')=>
  card(assigned.kind,[`Round ${iteration}: host verifying the ProofAuthor answer`,...assigned.text.split('\n')],spec,assigned.history);
export function theoryCard(s:TargetSummary,role:'ProofAuthor'|'TargetGenerator',history:History=[]) {
  const t=s.theory!;
  return card('target',[role==='ProofAuthor'?`Theory lemma ${t.module} → ProofAuthor attempt ${t.attempt}`:`Theory lemma ${t.module} → statement review (attempt ${t.attempt})`,
    `Theory: ${t.theory}`,`Law: ${t.law}`,`Example: ${t.example}`,`For witness: ${id12(t.witness)}`,...(t.last?[`Previous attempt ${t.last.status}: ${one(t.last.reason,300)}`]:[])],
    'A reusable lemma for fstar/theories. The host checks it with F*; TargetGenerator then reviews the statement. It does not change a checker verdict.',history);
}
export const supervisorCard=(stalled:number,rounds:readonly RoundNote[])=>card('checker',[`Supervisor: reviewing ${stalled} checker rounds without a verified result`,
  ...rounds.map(r=>`  Round ${r.iteration}${r.cohort?` (${r.cohort})`:''} ${r.status}: ${one(r.reason,200)}`)],
  'Meta-level review. The Supervisor may rewrite agent guidance and bench cohorts. It cannot edit code or change a host check.');
export const adviceCard=(note:string,g:Guidance,bench:readonly {cohort:string;rounds:number}[])=>card('checker',[`Supervisor advice: ${one(note,80)}`,`Diagnosis: ${note}`,
  `TargetGenerator guidance: ${g.TargetGenerator||'(none)'}`,`ProofAuthor guidance: ${g.ProofAuthor||'(none)'}`,`Benched: ${bench.map(b=>`${b.cohort} ×${b.rounds}`).join(', ')||'none'}`],
  'Advisory guidance appended to later agent tasks. No code or host check changed.');
