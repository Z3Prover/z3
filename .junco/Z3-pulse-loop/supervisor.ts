// Supervisor: a read-only meta agent consulted after stalled checker rounds. Its advice is advisory text and cohort benches only.
import { graph, syntax } from 'junco';
import { rotation, type Cohort } from './discovery.ts';
import type { ProofTask } from './target.ts';
import type { LibraryEntry } from './theory.ts';

export type Guidance={TargetGenerator:string;ProofAuthor:string};
export type RoundNote={iteration:number;cohort:string|null;status:string;reason:string};
export type Advice={guidance:Guidance;bench:{cohort:Cohort;rounds:number}[];note:string};

export function supervisorTask(o:{stalled:number;rounds:readonly RoundNote[];guidance:Guidance;benched:ReadonlyMap<string,number>;library:readonly LibraryEntry[];files:readonly string[]}):ProofTask {
  return graph.nodes.Task.create({kind:'prompt',text:[
    `Stall report: ${o.stalled} scanned checker rounds in a row ended without a verified proof or theory lemma.`,
    'Recent rounds, oldest first:',JSON.stringify(o.rounds),
    'Current guidance:',JSON.stringify(o.guidance),
    'Benched cohorts (turns left):',JSON.stringify(Object.fromEntries(o.benched)),
    'Theory library:',JSON.stringify(o.library.slice(-200).map(e=>({module:e.module,statement:e.statement}))),
    'Files you may read with read_proof (path argument):',o.files.join(' '),
    'workflow/target.ts builds the TargetGenerator task and the hook task; workflow/theory.ts the theory task, its checks and the review; workflow/rule-edit.ts the reviewed edit sites; workflow/continuous-target.ts one round.',
    `Return exactly one JSON object, no markdown. Keys: guidance (object with TargetGenerator and ProofAuthor: strings of 0–2,000 characters that replace the current guidance and are appended to those agents' tasks as advisory text), bench (array of at most 3 objects {cohort, rounds}: cohort one of ${rotation.join(', ')}; rounds 1–12 turns of that cohort to skip), note (1–600 characters: your diagnosis for the operator).`,
    'Guidance cannot grant permissions or change the JSON forms, the edit sites or any host check. Bench a cohort only when its recent rounds show neither a feasible hook assignment nor a new theory law.',
  ].join('\n'),spec:'Diagnose the stalled rounds; return advisory guidance and benches as one JSON object.'});
}

const exactly=(v:object,...names:string[])=>{const k=Object.keys(v).sort();return k.length===names.length && names.sort().every((n,i)=>k[i]===n);};
const record=(v:unknown):v is Record<string,unknown>=>!!v && typeof v==='object' && !Array.isArray(v);
export function readAdvice(settlement:unknown):Advice|{invalid:string} {
  try {
    const v=JSON.parse(syntax.finalText(settlement,'Supervisor'));
    const g=v?.guidance, b=v?.bench;
    if(record(v) && exactly(v,'guidance','bench','note') && record(g) && exactly(g,'TargetGenerator','ProofAuthor') &&
      [g.TargetGenerator,g.ProofAuthor].every(s=>typeof s==='string' && s.length<=2000) &&
      Array.isArray(b) && b.length<=3 && b.every(x=>record(x) && exactly(x,'cohort','rounds') && (rotation as readonly unknown[]).includes(x.cohort) &&
        Number.isSafeInteger(x.rounds) && (x.rounds as number)>=1 && (x.rounds as number)<=12) &&
      new Set(b.map((x:{cohort:string})=>x.cohort)).size===b.length && typeof v.note==='string' && v.note.length>=1 && v.note.length<=600)
      return {guidance:{TargetGenerator:g.TargetGenerator as string,ProofAuthor:g.ProofAuthor as string},bench:b,note:v.note};
  } catch {}
  return {invalid:'Supervisor did not return one normal advice object'};
}
