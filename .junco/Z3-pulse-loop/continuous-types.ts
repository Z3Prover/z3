import type { withCollectionRunner } from './collection-runner.ts';
import type { Paths } from './state.ts';
import type { Parent } from './publication.ts';
import type { ProofTask } from './target.ts';
import type { RecoveryWorkspace } from './recovery-tools.ts';
import type { Witness } from './discovery.ts';
import type { Library } from './theory.ts';

export type CampaignRuntime = {
  paths:Paths; parent:Parent; signal:AbortSignal; solver?:string; library:Library;
  collection:Parameters<typeof withCollectionRunner>[0]; recorder:Parameters<typeof withCollectionRunner>[1]; trace?:Parameters<typeof withCollectionRunner>[4];
  promote(workspace:string,tree:string,patch:string):Promise<void>;
};
export type Assessment = {task?:ProofTask; role?:'TargetGenerator'; outcome:'retry'|'verified'|'rejected'|'exhausted'|'deferred'|'theory'; reason:string};
export type TargetSummary = {kind:'target'; cohort:string; ordinal:number; seed:string; attempted:number; counts:Record<string,number>; queryCounts:Record<string,number>;
  eligible:number; offered:Witness[]; hooks:string[];
  selected?:{witness:Witness; hook:string; module:string; tests:string[]; obligation:string; positive:string; negative:string};
  theory?:{module:string; theory:string; law:string; example:string; witness:string; attempt:number; last?:{status:string; reason:string}};
  attempt:number; last?:{status:string; reason:string; diagnostic:string; report:unknown}};
export type RepairSummary = {kind:'repair'; file:string; line:number; name:string; diagnostic:string; attempt:number; last?:{status:string; reason:string; diagnostic:string}};
export type ProofRound = { assess(settlement:unknown):Promise<Assessment>; grant():RecoveryWorkspace|undefined; close():void; summary():TargetSummary|RepairSummary };
