// Theory lemma library: reusable F* laws in fstar/theories, checked by the host and reviewed by TargetGenerator.
import { constants, copyFileSync, existsSync, lstatSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs';
import { basename, dirname, join } from 'node:path';
import { graph, syntax } from 'junco';
import { cleanCmd, must, opam, unsafeLine, type Run } from './evaluation.ts';
import { evidenceBytes, saveEvidence } from './state.ts';
import { recoveryBuildDiagnostic } from './recovery-verify.ts';
import { one } from './factory-cards.ts';
import type { ProofTask } from './target.ts';
import type { Witness } from './discovery.ts';

// Verified private proofs and theory lemmas are pushed to this branch; nothing else is published.
export const PUBLISH={remote:'https://github.com/elefthei/z3.git',branch:'feat/fstar-proofs-junco',label:'elefthei/z3:feat/fstar-proofs-junco'};
export const publishGit=(dir:string,signal:AbortSignal)=>async(...args:string[])=>(await must(['/usr/bin/git','-c','core.hooksPath=/dev/null','-c','credential.helper=','-c','credential.https://github.com.helper=!/usr/bin/gh auth git-credential',
  '-c','user.name=Z3 Pulse proof factory','-c','user.email=proof@localhost',...args],{cwd:dir,signal})).trim();

export const theories={array:'Array',bitvector:'Bv',finitefield:'FiniteField'} as const;
export type Theory=keyof typeof theories;
export type TheoryRequest={iteration:number;id:string;theory:Theory;name:string;law:string;example:string};
export type LibraryEntry={module:string;theory:Theory;name:string;law:string;lemma:string;statement:string;base:string};
export type Library={dir:string;entries:LibraryEntry[]};
export const lawName=/^[A-Z][A-Za-z0-9]{2,39}$/;
export const moduleOf=(r:{theory:Theory;name:string})=>`Z3Law${theories[r.theory]}${r.name}`;
export const theoryCap=5;
const lemmaName=/^[a-z_][A-Za-z0-9_']{0,79}$/;
const maxModuleBytes=262_144;

function validEntry(e:unknown):e is LibraryEntry {
  if(!e || typeof e!=='object' || Array.isArray(e))return false;
  const v=e as Record<string,unknown>, names=['module','theory','name','law','lemma','statement','base'];
  if(Object.keys(v).length!==names.length || !names.every(k=>typeof v[k]==='string'))return false;
  const x=v as LibraryEntry;
  return Object.hasOwn(theories,x.theory) && lawName.test(x.name) && x.module===moduleOf(x) && lemmaName.test(x.lemma) &&
    x.law.length<=2000 && x.statement.length<=300 && /^[0-9a-f]{40}$/.test(x.base);
}
const indexOf=(clone:string):unknown[]=>{
  const path=join(clone,'fstar','theories','index.json');
  if(!existsSync(path))return [];
  const v=JSON.parse(evidenceBytes(path).toString());
  if(!Array.isArray(v))throw Error('Malformed theory library index');
  return v;
};
async function checkoutPublished(clone:string,signal:AbortSignal) {
  const g=publishGit(clone,signal);
  if(!existsSync(clone)){mkdirSync(clone,{mode:0o700});await g('init','-q');}
  await g('fetch','-q','--no-tags','--depth=1',PUBLISH.remote,`refs/heads/${PUBLISH.branch}`);
  await g('checkout','-q','--force','--detach','FETCH_HEAD');await g('clean','-qfdx');
  return g;
}

export function addToLibrary(lib:Library,entry:LibraryEntry,source:string):void {
  saveEvidence(join(lib.dir,entry.module+'.fst'),source,true);
  lib.entries.push(entry);
}

/** Reload the published library into the private store; entries without a regular bounded module are dropped. */
export async function fetchLibrary(clone:string,store:string,signal:AbortSignal):Promise<LibraryEntry[]> {
  await checkoutPublished(clone,signal);
  const kept:LibraryEntry[]=[];
  for(const e of indexOf(clone)) {
    const file=validEntry(e)?join(clone,'fstar','theories',e.module+'.fst'):undefined, s=file?lstatSync(file,{throwIfNoEntry:false}):undefined;
    if(!validEntry(e) || !s?.isFile() || s.size>maxModuleBytes || kept.some(k=>k.module===e.module)){console.warn('Dropping theory library entry:',JSON.stringify(e).slice(0,200));continue;}
    saveEvidence(join(store,e.module+'.fst'),evidenceBytes(file!),true);kept.push(e);
  }
  return kept;
}

/** Push every private library module missing from the branch head. Recomputed from the head, so a failed push is retried next time. */
export async function pushLibrary(clone:string,lib:Library,signal:AbortSignal):Promise<{commit:string;files:string[]}|null> {
  const mine=[...lib.entries], g=await checkoutPublished(clone,signal), dir=join(clone,'fstar','theories');
  mkdirSync(dir,{recursive:true});
  for(const e of mine)writeFileSync(join(dir,e.module+'.fst'),evidenceBytes(join(lib.dir,e.module+'.fst')));
  const ours=new Set(mine.map(e=>e.module));
  const index=[...indexOf(clone).filter((e):e is LibraryEntry=>validEntry(e) && !ours.has(e.module)),...mine].sort((a,z)=>a.module<z.module?-1:a.module>z.module?1:0);
  writeFileSync(join(dir,'index.json'),JSON.stringify(index,null,2)+'\n');
  await g('add','--','fstar/theories');
  const files=(await g('diff','--cached','--name-only')).split('\n').filter(Boolean);
  if(!files.length)return null;
  const modules=mine.filter(e=>files.includes(`fstar/theories/${e.module}.fst`));
  const message=[one(`Verified theory lemma${modules.length>1?'s':''}: ${modules.map(e=>e.module).join(', ')}`,72),
    ...modules.map(e=>`${e.module} (${e.theory})\nLaw: ${e.law}\nMain lemma: ${e.lemma}\nChecked with F* against ${e.base}`)].join('\n\n');
  await g('commit','-q','-m',message);
  await g('push','-q',PUBLISH.remote,`HEAD:refs/heads/${PUBLISH.branch}`);
  return {commit:await g('rev-parse','HEAD'),files};
}

const pragma=/^#(?:set|push|reset)-options\s+"(?:\s*--(?:(?:initial_|max_)?i?fuel|z3rlimit|z3rlimit_factor)\s+\d{1,4}|\s*--split_queries\s+(?:always|on_failure|no))+\s*"$/;
/** Host policy before F*: the first failing reason, or null. */
export function checkTheorySource(module:string,text:string):string|null {
  if(text.length>40_000)return 'Theory module exceeds 40,000 characters';
  const lines=text.split('\n');
  if(lines[0]!==`module ${module}`)return `First line must be exactly: module ${module}`;
  // unsafeLine misses tadmit, admit_termination and assume_strictly_positive: refuse every such identifier.
  const unsafe=lines.find(l=>unsafeLine.test(l))??/[A-Za-z0-9_']*(?:admit|assume)[A-Za-z0-9_']*/i.exec(text)?.[0];
  if(unsafe!==undefined)return `Unsafe proof marker or flag: ${one(unsafe,120)}`;
  const m=/\b(?:Tactics|Reflection|tadmit|synth_by_tactic|assert_by_tactic|postprocess_with|friend)\b|\bby\s*\(|%splice/.exec(text);
  if(m)return `Tactics, reflection and friend are not allowed: ${m[0]}`;
  const bad=lines.find(l=>/#(?:set|push|reset)-options/.test(l) && !pragma.test(l.trim()));
  if(bad!==undefined)return `Option pragma may only set fuel, ifuel, z3rlimit, z3rlimit_factor or split_queries, on one line: ${one(bad,120)}`;
  if(!/:\s*Lemma\b/.test(text))return 'Module states no Lemma';
  return null;
}

const anchors:Record<Theory,string>={
  array:'`Z3SortedArray.model` (Z3SortedArray.fsti) ties interpreted select, store and array-ext to an algebra with read-over-write `laws`; `Z3ArrayTheory` has the concrete function-array lemmas.',
  bitvector:'`Z3SortedBv.add_model`, `word_model`, `order_model` and `exhaustive_model` constrain a valuation of bit-vector expressions; `Z3BvTheory` defines `bv n` over `FStar.UInt` with extract and concat.',
  finitefield:'`Z3SortedFiniteField.model` with `evaluate_at`, `truth_at` and `calculate` (arithmetic modulo p); `Z3FiniteFieldTheory` is the abstract field record.',
};
export function theoryTask(o:{iteration:number;req:TheoryRequest;w:Witness;module:string;library:readonly LibraryEntry[];guidance:string;previous?:{task:ProofTask;reason:string;diagnostic:string}}):ProofTask {
  const {iteration,req,w,module,library,guidance,previous}=o;
  const text=[`Theory library task ${module} (iteration ${iteration}). Prove one reusable lemma. This does not edit the checker.`,
    ...(previous?[`Checkpoint rejected the previous attempt: ${one(previous.reason,2000)}`,`Untrusted verifier diagnostic: ${previous.diagnostic.slice(-1800)}`]:[]),
    `Law (${req.theory}): ${req.law}`,`Example instance: ${req.example}`,`Untrusted native excerpt from the witness that needs it: ${JSON.stringify(one(w.representative,2000))}`,
    `Edit only fstar/theories/${module}.fst with edit_proof. It exists and holds its module line${previous?' and your previous text':''}. Read any fstar/Z3*.fst, fstar/Z3*.fsti and fstar/theories/Z3Law*.fst with read_proof.`,
    `State the law over the checker's existing semantics so reviewed code can use it later: ${anchors[req.theory]}`,
    'Rules: the first line stays `module <name>`; at most 40,000 characters; no identifier or comment may contain admit or assume; magic, tactics (`by (…)`, FStar.Tactics) and friend are not allowed either; option pragmas on one line with only --fuel, --ifuel (and their initial_/max_ forms), --z3rlimit, --z3rlimit_factor, --split_queries. Helper lemmas are welcome. You may open checker modules and earlier theory modules.',
    'The host runs F* with every warning as an error. It first verifies any checker module you depend on that the checker build does not cover; if the host reports that one does not verify, restate the law without it. A reviewer then compares your main lemma with the law.',
    `Theory library so far: ${JSON.stringify(library.slice(-200).map(e=>({module:e.module,lemma:e.lemma,statement:e.statement})))}`,
    ...(guidance?[`Supervisor guidance (advisory; not permissions): ${one(guidance,2000)}`]:[]),
    'Return an edit report that names the main lemma. If the law is false or cannot be stated over these definitions, return INFEASIBLE: followed by the reason.',
  ].join('\n');
  return previous?{...previous.task,text,history:[...previous.task.history,{node:'Checkpoint',desc:one(previous.reason,2000),handoff:previous.diagnostic.slice(-1800)}]}
    :graph.nodes.Task.create({kind:'prompt',text,spec:'Prove the requested law as one F* module in fstar/theories, or state infeasibility.'});
}

export function reviewTask(iteration:number,req:TheoryRequest,module:string,source:string):ProofTask {
  return graph.nodes.Task.create({kind:'prompt',text:[
    `Iteration ${iteration}. Statement review for theory module ${module}. F* has already verified it. Decide only whether it states the requested law.`,
    `Requested law (${req.theory}): ${req.law}`,`Example instance: ${req.example}`,
    'Accept only if one top-level lemma states the law in general form over the checker\'s model definitions for this theory, with satisfiable hypotheses and a conclusion that is not trivially true. Reject a weaker or different statement, a single concrete instance, a lemma whose hypotheses already contain its conclusion, and contradictory hypotheses.',
    'Return exactly one JSON object, no markdown. Accept: keys iteration (integer), accept (true), lemma (the lemma\'s top-level name), statement (its meaning in one line, 1–300 characters). Reject: keys iteration, accept (false), reason (1–2,000 characters).',
    'Untrusted module source:',source,
  ].join('\n'),spec:'Accept or reject the lemma statement against the requested law.'});
}

const exactly=(v:object,...names:string[])=>{const k=Object.keys(v).sort();return k.length===names.length && names.sort().every((n,i)=>k[i]===n);};
export function readReview(settlement:unknown,iteration:number,source:string):{accept:true;lemma:string;statement:string}|{accept:false;reason:string}|{deferred:string} {
  try {
    const v=JSON.parse(syntax.finalText(settlement,'TargetGenerator'));
    if(v && typeof v==='object' && !Array.isArray(v) && v.iteration===iteration) {
      if(exactly(v,'iteration','accept','lemma','statement') && v.accept===true && typeof v.lemma==='string' && lemmaName.test(v.lemma) &&
        new RegExp(`^let\\s+(?:rec\\s+)?${v.lemma}\\b`,'m').test(source) && typeof v.statement==='string' && v.statement.length>=1 && v.statement.length<=300)
        return {accept:true,lemma:v.lemma,statement:v.statement};
      if(exactly(v,'iteration','accept','reason') && v.accept===false && typeof v.reason==='string' && v.reason.length>=1 && v.reason.length<=2000)
        return {accept:false,reason:v.reason};
    }
  } catch {}
  return {deferred:'Reviewer did not return one normal verdict bound to this iteration'};
}

export type RunWith=<T>(fn:(run:Run)=>Promise<T>)=>Promise<T>;
/** F* on one theory module: dependency scan, uncovered checker modules, then library dependencies and the candidate, warnings as errors. */
export async function verifyTheory(o:{fstarExe:string;opamSwitch:string;flat:string;z3:string;cache:string;seedCache?:string;dir:string;library:string;module:string;source:string;runWith:RunWith;signal:AbortSignal}):Promise<{ok:true}|{ok:false;reason:string;diagnostic:string}> {
  const src=join(o.dir,'src'), name=`${o.module}.fst`;
  mkdirSync(src,{mode:0o700});
  writeFileSync(join(src,name),o.source,{flag:'wx',mode:0o600});
  for(const n of readdirSync(o.library))if(/^Z3Law\w+\.fst$/.test(n))copyFileSync(join(o.library,n),join(src,n),constants.COPYFILE_FICLONE);
  if(!existsSync(o.cache)) {
    mkdirSync(dirname(o.cache),{recursive:true,mode:0o700});
    if(o.seedCache)await must(['/bin/cp','-a','--reflink=auto','--',o.seedCache,o.cache],{cwd:o.dir,signal:o.signal});
    else mkdirSync(o.cache,{mode:0o700});
  }
  const version=/Z3 version (\d+\.\d+\.\d+)/.exec(await must([o.z3,'--version'],{cwd:o.dir,signal:o.signal}))?.[1];
  if(!version)throw Error('Theory solver reports no version');
  const fstar=async(args:string[],log:string|undefined,minutes:number)=>{
    const started=Date.now();
    const r=await o.runWith(run=>run(cleanCmd(opam({opamSwitch:o.opamSwitch},o.fstarExe,...args)),{cwd:src,log,signal:o.signal,timeoutMs:minutes*60_000}))
      .catch(e=>{o.signal.throwIfAborted();if(String(e).includes('timeout:'))return {code:-1,stdout:'',stderr:''};throw e;});
    return {...r,timedOut:Date.now()-started>=minutes*60_000};
  };
  const text=(log:string)=>existsSync(log)?readFileSync(log,'utf8').replace(/\x1b\[[0-9;]*[A-Za-z]/g,''):'';
  const tail=(log:string)=>text(log).slice(-1800);
  const diagnose=(log:string)=>{const d=recoveryBuildDiagnostic(text(log));return (d==='See after/build.log for the failed checker build'?'F* rejected the theory module':d).replace('at fstar/Z3Law','at fstar/theories/Z3Law');};
  const dep=await fstar(['--dep','full',name,'--include',o.flat,'--cache_dir',o.cache,'--already_cached','Prims,FStar'],undefined,5);
  writeFileSync(join(o.dir,'dep.log'),dep.stdout+dep.stderr,{flag:'wx',mode:0o600});
  if(dep.code!==0)return {ok:false,reason:'F* could not resolve the module dependencies',diagnostic:(dep.stdout+dep.stderr).slice(-1800)};
  const lines=(dep.stdout+dep.stderr).replace(/\\\r?\n/g,' ').split(/\r?\n/);
  const deps=new Set(lines.filter(l=>/^ALL_FSTI?_FILES\s*=/.test(l)).flatMap(l=>l.replace(/^[^=]*=/,'').trim().split(/\s+/)).map(f=>basename(f)));
  const flags=['--timing','--message_format','human','--warn_error','@1..999','--cache_checked_modules','--cache_dir',o.cache,'--include',o.cache,'--include',o.flat,'--smt',o.z3,'--z3version',version];
  const many=(files:string[])=>files.length>1?['--ext','fly_deps=0']:[];
  const missing=[...deps].filter(n=>/^Z3\w+\.fsti?$/.test(n) && !/^Z3Law/.test(n) && existsSync(join(o.flat,n)) && !existsSync(join(o.cache,n+'.checked'))).sort();
  if(missing.length) {
    const log=join(o.dir,'deps.log'), r=await fstar([...flags,...many(missing),...missing.map(n=>join(o.flat,n))],log,60);
    if(r.code!==0)return {ok:false,reason:`Checker modules outside the checker build did not verify${r.timedOut?' within 60 minutes':''}: ${missing.join(', ')}. Restate the law without the module F* names.`,diagnostic:`${diagnose(log)}\n${tail(log)}`};
  }
  const files=[...[...deps].filter(n=>/^Z3Law\w+\.fst$/.test(n) && n!==name).sort(),name];
  const log=join(o.dir,'fstar.log'), r=await fstar([...flags,...many(files),...files],log,30);
  if(r.code!==0) {
    const failing=/^\* Error \d+ at (Z3Law\w+\.fst)\(/m.exec(text(log))?.[1];
    const reason=r.timedOut?'F* did not finish within 30 minutes':diagnose(log);
    return {ok:false,reason:failing && failing!==name?`Library module ${failing} does not verify on this parent; do not depend on it. ${reason}`:reason,diagnostic:tail(log)};
  }
  if(!existsSync(join(o.cache,`${name}.checked`)))return {ok:false,reason:'F* produced no checked module for the theory module',diagnostic:tail(log)};
  return {ok:true};
}
