import { join } from 'node:path';
import { homedir } from 'node:os';
import { existsSync, mkdirSync, rmSync } from 'node:fs';
import { setTimeout as sleep } from 'node:timers/promises';
import { isDeepStrictEqual as same } from 'node:util';
import { agent, graph, JuncoGraph, schedules, syntax, tools } from 'junco';
import { ModelRuntime } from '@earendil-works/pi-coding-agent';
import { serveFactoryMonitor } from './factory-monitor.ts';
import { SqliteTracer } from 'junco-frontend-sqlite';
import type { TSchema } from 'typebox';
import topology from './continuous.yml' with {type:'text'};
import { acquire, current, next, paths, prepare, privateCampaignPaths, promotePrivateProof, type Paths } from './state.ts';
import { check, oid, type Parent } from './publication.ts';
import { rotation, seal, type Cohort } from './discovery.ts';
import { recoveryTools, snapshotWorkspace, type RecoveryWorkspace } from './recovery-tools.ts';
import { startBaseline, openRepairRound } from './continuous-repair.ts';
import { openTargetRound } from './continuous-target.ts';
import { buildSolver, produceCertificates } from './continuous-certificates.ts';
import { evaluationPaths, prCandidateFailure } from './evaluation.ts';
import { adviceCard, baselineCard, errorCard, laneCard, one, proofsCard, repairCard, selectedCard, solverCard, startedCard, supervisorCard, targetsCard, theoryCard, verdictCard, type Card } from './factory-cards.ts';
import type { CampaignRuntime, ProofRound } from './continuous-types.ts';
import type { ProofTask } from './target.ts';
import { fetchLibrary, PUBLISH, publishGit, pushLibrary } from './theory.ts';
import { readAdvice, supervisorTask, type Guidance, type RoundNote } from './supervisor.ts';

type Lane='certificates'|'checker';
// certificates: solver|measured|error; checker: baseline|assigned|started|verified|theory|guidance|exhausted|deferred|empty|error|suspended
export type Event=Card & {lane:Lane;status:string;next:string;details:Record<string,unknown>};
type Role='ProofAuthor'|'TargetGenerator'|'Supervisor';
type Action={event:Event;assignment?:{role:Role;task:ProofTask}};
type Target=Awaited<ReturnType<typeof openTargetRound>>;
const backoff=60_000, restartAfter=15*60_000;
const event=(lane:Lane,status:string,card:Card,next:string,details:Record<string,unknown>={}):Event=>({...card,lane,status,next,details});
const failed=(lane:Lane,reason:string)=>event(lane,'error',errorCard(lane,reason),'Retrying in 60 s',{reason});
/** Cherry-pick private commits from..tip onto the fetched branch head as one commit and push it as a fast-forward. */
async function pushVerified(o:{repo:string;dir:string;from:string;tip:string;message:string;signal:AbortSignal}) {
  const {remote,branch}=PUBLISH;
  const g=publishGit(o.dir,o.signal);
  if(!existsSync(o.dir)){mkdirSync(o.dir,{mode:0o700});await g('init','-q');}
  // The private repository stays remote-free: this clone reads it by path and holds the only credentials.
  await g('fetch','-q','--no-tags',o.repo,'HEAD');check(await g('rev-parse','FETCH_HEAD')===o.tip,'Private repository moved during publication');
  await g('fetch','-q','--no-tags',remote,`refs/heads/${branch}`);const head=await g('rev-parse','FETCH_HEAD');
  await g('checkout','-q','--force','--detach',head);await g('clean','-qfdx');
  const files=(await g('diff','--name-only',o.from,o.tip)).split('\n').filter(Boolean);
  try{await g('cherry-pick','--no-commit',`${o.from}..${o.tip}`);}
  catch(error){await g('cherry-pick','--abort').catch(()=>g('reset','-q','--hard',head));throw error;}
  await g('commit','-q','-m',o.message);const commit=await g('rev-parse','HEAD');
  await g('push','-q',remote,`HEAD:refs/heads/${branch}`);
  return {commit,files};
}

// One outstanding completion per lane. A slow compiler cannot hold the solver lane at a scheduler barrier.
export class Completions {
  private items:Action[]=[];
  private wake?:()=>void;
  private jobs=new Map<Lane,Promise<void>>();
  constructor(private signal:AbortSignal) {}
  start(lane:Lane,op:()=>Promise<Action>) {
    check(!this.jobs.has(lane),'Duplicate '+lane+' job');
    const job=Promise.resolve().then(op).catch(error=>({event:failed(lane,String(error).slice(-1600))})).then(result=>{this.jobs.delete(lane);this.post(result);});
    this.jobs.set(lane,job);
  }
  post(a:Action){if(this.signal.aborted)return;this.items.push(a);this.wake?.();}
  async take() {
    this.signal.throwIfAborted();
    if(!this.items.length) {
      const {promise:waiting,resolve}=Promise.withResolvers<void>(), wake=()=>resolve();
      this.wake=wake; this.signal.addEventListener('abort',wake,{once:true});
      try{await waiting;}finally{this.signal.removeEventListener('abort',wake);this.wake=undefined;}
    }
    this.signal.throwIfAborted();return this.items.shift()!;
  }
  async join() {await Promise.all(this.jobs.values());}
}

type Host={start():void; settled(role:Role,value:unknown):void; take():Promise<Action>; acknowledge(event:Event):void; publish(event:Event):Promise<string>; running(lane:Lane):string};
export const Factory:syntax.DeterministicNode<Host>=({context,edges,policy})=>new graph.nodes.Deterministic<TSchema,unknown>(async function*(){
  let input=yield [],sequence=0,previous:Event|undefined;
  const all=(id:string)=>input.messages.get(graph.EdgeId.create(id))??[];
  const get=(id:string)=>{const a=all(id);check(a.length<=1,'Duplicate '+id);return a[0];};
  const send=(id:string,payload:unknown)=>graph.Message.create(edges.get(id)!,payload);
  while(true){
    const boot=all('boot'),credit=all('next-target'),proposal=get('target-proposed'),author=get('author-settled'),advice=get('advised');
    if(proposal!==undefined)context.settled('TargetGenerator',proposal);
    if(author!==undefined)context.settled('ProofAuthor',author);
    if(advice!==undefined)context.settled('Supervisor',advice);
    if(boot.length || credit.length){
      // Boot and every credit carry one status card per lane; they stay Running while this activation waits.
      if(boot.length){check(!previous && sequence===0 && !credit.length && boot.length===2,'Repeated bootstrap');context.start();}
      else { check(previous && credit.length===2 && credit.every(c=>typeof c==='object' && c!==null && (c as {sequence?:unknown}).sequence===sequence),'Out-of-order factory credit'); context.acknowledge(previous); }
      const a=await context.take(); previous=a.event;
      const batch=[send('measured-outcome',{...a.event,sequence:++sequence})];
      if(a.assignment) batch.push(send(a.assignment.role==='ProofAuthor'?'proof-task':a.assignment.role==='Supervisor'?'stalled':'measured-targets',a.assignment.task));
      input=yield batch;
    }else{check(proposal!==undefined||author!==undefined||advice!==undefined,'Empty factory delivery');input=yield [];}
  }
},policy);
export const Record:syntax.DeterministicNode<Host>=({context,edges,policy})=>new graph.nodes.Deterministic<TSchema,unknown>(async function*(){
  let input=yield [],sequence=0;
  while(true){const rows=input.messages.get(graph.EdgeId.create('measured-outcome'));check(rows?.length===1,'Expected one outcome');
    const e=rows[0] as Event & {sequence:number};check(e.sequence===++sequence,'Out-of-order outcome');
    // A verified round or an accepted theory lemma: push it before Factory looks for more regressions.
    const pushed=e.lane==='checker' && (e.status==='verified' || e.status==='theory') ? await context.publish(e) : undefined;
    console.log(JSON.stringify({sequence,lane:e.lane,status:e.status,summary:e.text.split('\n')[0],...pushed?{pushed}:{}}));
    const other:Lane=e.lane==='checker'?'certificates':'checker';
    const credit=(lane:Lane,text:string)=>graph.Message.create(edges.get('next-target')!,{...laneCard(lane,text),sequence,lane});
    input=yield [graph.Message.create(edges.get('round-verdict')!,e),credit(e.lane,pushed?`${e.next}\n${pushed}`:e.next),credit(other,context.running(other))];
  }
},policy);

function factoryHost(rt:CampaignRuntime,fail:(code:number)=>void){
  const q=new Completions(rt.signal);
  const delay=(ms:number)=>ms?sleep(ms,undefined,{signal:rt.signal}):Promise.resolve();
  let certOrdinal=0,ordinal=0,iteration=0,round:ProofRound|undefined,target:Target|undefined,base:Awaited<ReturnType<typeof startBaseline>>|undefined;
  // What each lane is doing now: its last acknowledged `next`, or the boot job.
  const now:Record<Lane,string>={certificates:`Building the Z3 solver from ${rt.parent.P.slice(0,12)}`,checker:`Round ${iteration+1}: checker baseline build at ${rt.parent.P.slice(0,12)}`};
  let assigned:Card|undefined;
  let expected:Role|undefined,advances=false;
  // Supervisor: consulted after `stallAfter` scanned, non-benched rounds in a row without a verified proof or theory lemma.
  const stallAfter=3;
  let guidance:Guidance={TargetGenerator:'',ProofAuthor:''},stalled=0,skipped=false,consults=0,sources:string|undefined,consultFiles:RecoveryWorkspace|undefined;
  const benched=new Map<Cohort,number>(),notes:RoundNote[]=[];
  const pauseAfter=(status:string)=>status==='error'||status==='exhausted'&&!advances||advances&&ordinal%rotation.length===0&&status!=='verified'&&status!=='theory';
  const nextCohort=(n:number)=>`Z3 proof terms for cohort ${rotation[n%rotation.length]} #${n}`;
  // Private commits after `published` are not yet on the publish branch. A failed push is retried with the next verified round.
  let published=rt.parent.P;
  async function publish(e:Event):Promise<string>{
    const lines:string[]=[],tip=rt.parent.P;
    if(tip!==published)try{
      const r=await pushVerified({repo:rt.paths.repo,dir:join(rt.paths.state,'publish'),from:published,tip,signal:rt.signal,
        message:`Verified Pulse proof: ${one(e.text.split('\n')[0]!,60)}\n\n${e.text}`});
      published=tip;lines.push(`Pushed ${r.commit.slice(0,12)} to ${PUBLISH.label} (${r.files.join(', ')}).`);
    }catch(error){lines.push(`${PUBLISH.label} push failed: ${one(String(error),400)}`);}
    // Recomputed from the branch head, so a failed library push is retried by the next publish.
    try{const r=await pushLibrary(join(rt.paths.state,'publish-library'),rt.library,rt.signal);if(r)lines.push(`Pushed ${r.commit.slice(0,12)} to ${PUBLISH.label} (${r.files.join(', ')}).`);}
    catch(error){lines.push(`${PUBLISH.label} theory push failed: ${one(String(error),400)}`);}
    return lines.join('\n')||`${PUBLISH.label}: no new verified commit to push.`;
  }
  function solver(ms=0){q.start('certificates',async()=>{
    await delay(ms);if(ms)rmSync(join(rt.paths.state,'solver'),{recursive:true,force:true});
    const s=await buildSolver(rt);rt.solver=s.exe;
    return {event:event('certificates','solver',solverCard(s),nextCohort(certOrdinal),s)};
  });}
  function certificate(ms=0){q.start('certificates',async()=>{
    await delay(ms);const r=await produceCertificates(rt,certOrdinal);check(r.ordinal===certOrdinal,'Wrong proof cohort');certOrdinal++;
    const {examples:_,...receipt}=r;
    return {event:event('certificates','measured',proofsCard(r),nextCohort(certOrdinal),receipt)};
  });}
  function finish(outcome:'verified'|'exhausted'|'deferred'|'empty',reason:string,status:string=outcome):Action{
    const summary=round?.summary(), id=target?.targetId??null, n=advances?ordinal:null, ok=outcome==='verified', head=rt.parent.P;
    const run=join(rt.paths.state,'runs',String(iteration));
    seal(join(run,'result.json'),{iteration,ok,accepted_change:Number(ok),commit:ok?head:null,reason});
    seal(join(run,'round-verdict.json'),{iteration,ordinal:n,outcome,targetId:id,head});
    round?.close();round=target=undefined;expected=undefined;
    notes.push({iteration,cohort:advances?rotation[ordinal%rotation.length]!:null,status,reason:one(reason,600)});if(notes.length>12)notes.shift();
    if(status==='verified'||status==='theory')stalled=0;else if(advances&&!skipped)stalled++;
    skipped=false;if(advances)ordinal++;
    const extra:string[]=[];
    if(summary?.kind==='target'){
      // Measured gaps stay visible even when no edit site could take them.
      if(outcome==='empty' && summary.eligible>0)extra.push('',...targetsCard(summary).text.split('\n').slice(1));
      const r=summary.last?.report as {beforeVerdict?:string;afterVerdict?:string|null;afterFamily?:number|null}|undefined;
      if(r && typeof r==='object' && 'beforeVerdict' in r)extra.push(`Before: ${r.beforeVerdict}; after: ${r.afterVerdict ?? 'missing'}; selected family after: ${r.afterFamily ?? 'n/a'}`);
    }
    return {event:event('checker',status,verdictCard(summary?.kind??'checker',iteration,status,reason,head,extra),
      `Round ${iteration+1}: checker baseline build at ${head.slice(0,12)}${pauseAfter(status)?' after a 60 s pause':''}`,
      {iteration,ordinal:n,targetId:id,reason,head})};
  }
  function hand(role:'TargetGenerator'|'ProofAuthor',task:ProofTask):Action{
    check(!expected && round,'Grant already in use');expected=role;
    const summary=round!.summary();
    const card=summary.kind==='repair'?repairCard(summary,task.history):summary.theory?theoryCard(summary,role,task.history):role==='TargetGenerator'?targetsCard(summary):selectedCard(summary,task.history);
    assigned=card;
    return {event:event('checker','assigned',card,`Round ${iteration}: waiting for ${role}\n${card.text}`,
      {iteration,ordinal:advances?ordinal:null,role,assignedTaskId:task.taskId,summary}),assignment:{role,task}};
  }
  function begin(ms=0){q.start('checker',async()=>{
    await delay(ms);iteration=next(rt.paths);advances=false;
    const b=await startBaseline(rt),head=rt.parent.P,green=b.before.buildOk;base=b;
    return {event:event('checker','baseline',baselineCard(iteration,head,b.before,b.failure),
      green?`Round ${iteration}: measuring checker gaps on discovery cohort ${rotation[ordinal%rotation.length]} #${ordinal}`:`Round ${iteration}: assigning the failing lemma to ProofAuthor`,
      {iteration,head,buildOk:green,tested:b.before.tested,pending:b.before.pending,failure:b.failure??null})};
  });}
  function proceed(){
    const b=base;check(b,'No measured baseline');base=undefined;
    q.start('checker',async()=>{
      if(b.before.buildOk){check(!prCandidateFailure(b.before),'Incomplete green checker control');advances=true;
        sources=join(evaluationPaths(rt.paths,b.out).worktree,'fstar');
        const cohort=rotation[ordinal%rotation.length]!,left=benched.get(cohort);
        const skip=left?`Cohort ${cohort} benched by Supervisor (${left-1} more turns)`:undefined;
        if(left && left>1)benched.set(cohort,left-1);else benched.delete(cohort);
        target=await openTargetRound(rt,iteration,ordinal,b.out,b.before,{guidance,skip});round=target;skipped=target.benched;
        const task=await target.generate();return task?hand('TargetGenerator',task):finish(target.benched?'deferred':'empty',target.reason);
      }
      const repair=await openRepairRound(rt,iteration,b);round=repair;const task=await repair.start();return task?hand('ProofAuthor',task):finish('exhausted','No admissible compiler repair');
    });
  }
  function consult():Action{
    check(!expected && !round,'Supervisor consult inside a round');
    const root=join(rt.paths.state,'supervisor',String(++consults));
    mkdirSync(join(rt.paths.state,'supervisor'),{recursive:true,mode:0o700});
    consultFiles=snapshotWorkspace({root,fstar:sources&&existsSync(sources)?sources:null,library:rt.library.dir,workflow:import.meta.dir,active:()=>expected==='Supervisor'});
    const task=supervisorTask({stalled:stallAfter,rounds:notes,guidance,benched,library:rt.library.entries,files:[...consultFiles.files].sort()});
    const c=supervisorCard(stallAfter,notes);assigned=c;expected='Supervisor';
    return {event:event('checker','assigned',c,`Supervisor: reviewing the last ${stallAfter} checker rounds\n${c.text}`,{role:'Supervisor',assignedTaskId:task.taskId,consult:consults}),
      assignment:{role:'Supervisor',task}};
  }
  function advise(value:unknown):Action{
    const a=readAdvice(value);consultFiles=undefined;
    if(!('invalid' in a)){guidance=a.guidance;for(const b of a.bench)benched.set(b.cohort,b.rounds);}
    seal(join(rt.paths.state,'supervisor',`${consults}.advice.json`),a);
    const c='invalid' in a?adviceCard(a.invalid,guidance,[]):adviceCard(a.note,a.guidance,a.bench);
    return {event:event('checker','guidance',c,`Round ${iteration+1}: checker baseline build at ${rt.parent.P.slice(0,12)}`,{consult:consults})};
  }
  return {
    start(){solver();begin();},take:()=>q.take(),publish,running:(lane:Lane)=>now[lane],
    grant:()=>expected==='ProofAuthor'?round?.grant():undefined,
    snapshot:()=>expected==='Supervisor'?consultFiles:undefined,
    settled(role:Role,value:unknown){check(expected===role && assigned && (role==='Supervisor' || round),'Stale agent settlement');expected=undefined;
      if(role==='Supervisor'){q.start('checker',async()=>advise(value));return;}
      if(role==='ProofAuthor'){
        const s=round!.summary();
        const c=startedCard(iteration,assigned!,s.kind==='target' && s.theory?'Host verification of a theory lemma: policy scan, then F* with every warning as an error.':undefined);
        q.post({event:event('checker','started',c,c.text,{iteration})});
      }
      q.start('checker',async()=>{
        if(role==='TargetGenerator')check(target,'No measured target');
        const v=role==='TargetGenerator'?await target!.propose(value):await round!.assess(value);
        if(v.task)return hand(v.role??'ProofAuthor',v.task);
        return v.outcome==='theory'?finish('deferred',v.reason,'theory'):finish(v.outcome==='verified'?'verified':v.outcome==='deferred'?'deferred':'exhausted',v.reason);
      });
    },
    acknowledge(e:Event){
      now[e.lane]=e.next;
      if(e.lane==='certificates'){if(e.status==='error' && !rt.solver)solver(backoff);else certificate(e.status==='error'?backoff:0);return;}
      if(e.status==='assigned'||e.status==='started')return;
      if(e.status==='baseline'){proceed();return;}
      if(e.status==='suspended'){q.start('checker',async()=>{await delay(restartAfter);fail(75);throw Error('Restarting the factory');});return;}
      if(e.status==='error'){
        const reason=String(e.details.reason);
        if(/unsupported command effect|shell infrastructure failure/.test(reason) && rt.collection){
          rt.collection=undefined;console.error('Checker lane: native process tracing failed; host commands now run untraced');
        }
        expected=undefined;base=undefined;
        const dir=join(rt.paths.state,'runs',String(iteration)),has=(name:string)=>existsSync(join(dir,name));
        // Ambiguity after a promotion or repair admission is not authority to retry or advance the private tip.
        let ambiguous=!iteration || current(rt.paths)!==iteration || ['private-promotion.json','repair-attempts','result.json','round-verdict.json'].some(has);
        if(!ambiguous)try{target?.abandon(reason);}catch(error){console.error('Checker lane: could not seal the abandoned target:',error);ambiguous=true;}
        if(ambiguous){
          round?.close();round=target=undefined;
          console.error('Checker lane suspended after an ambiguous transition; certificate production continues:',reason);
          q.start('checker',async()=>({event:event('checker','suspended',verdictCard('checker',iteration,'suspended',reason,rt.parent.P,[]),
            'Suspended: fresh restart in 15 minutes; all factory state is discarded',{iteration,reason})}));
          return;
        }
        advances=has(join('discovery','round.json'));
        finish('deferred',reason);
      }
      if(stalled>=stallAfter){stalled=0;q.start('checker',async()=>consult());return;}
      begin(pauseAfter(e.status)?backoff:0);
    },
    async close(){round?.close();expected=undefined;await q.join();}
  };
}

// Pi's saved Copilot catalog (2026-11-22): Opus 1M and Astra 1.05M. No virtual aliases or escalation.
const WORKER = { model: 'github-copilot/claude-opus-5.5', thinking: 'high' } as const;
const LEADER = { model: 'github-copilot/gpt-6.2-astra', thinking: 'high' } as const;
const ladder = { smol: WORKER, low: WORKER, med: WORKER, high: LEADER, xhigh:{...LEADER,thinking:'xhigh'} } satisfies schedules.Ladder;
/** The worker shares the operator's UID by explicit choice. This environment is not confinement. */
async function openCollection(p: Paths) {
  const home = join(p.state, 'worker', 'home');
  mkdirSync(home, { recursive: true, mode: 0o700 });
  const opamRoot = process.env.OPAMROOT ?? join(homedir(), '.opam');
  return tools.ToolCollection.create(p.worktree, { bash: {
    commandPrefix: 'ulimit -t 1800', exposeSessionEnvironment: false,
    spawnHook: ({ command, cwd }) => ({ command, cwd, env: {
      HOME: home, PATH: `${opamRoot}/${p.opamSwitch}/bin:/usr/local/bin:/usr/bin:/bin`,
      LANG: 'C.UTF-8', OPAMROOT: opamRoot, OPAMSWITCH: p.opamSwitch, GIT_TERMINAL_PROMPT: '0',
    } }),
  } });
}
async function loadLadder(signal: AbortSignal) {
  const store = process.env.Z3_PULSE_LOOP_MODEL_STORE;
  if (!store || !existsSync(store)) throw Error('Z3_PULSE_LOOP_MODEL_STORE must name the provisioned private Pi catalog');
  const models = await ModelRuntime.create({ modelsStorePath: store, allowModelNetwork: false, refreshOnCreate: false, signal });
  const r = await models.refresh({ providers: ['github-copilot'], allowNetwork: false, signal });
  if (r.aborted || r.errors.size || !(await models.listCredentials({ signal })).some(c=>c.providerId==='github-copilot')) throw Error('Pinned catalog refresh or saved Copilot login unavailable');
  const catalog = await models.getAvailable('github-copilot');
  for (const [id, window, input, output, cached, write] of [['claude-opus-5.5',1000000,4,20,0.2,5],['gpt-6.2-astra',1050000,8,40,0.4,10]] as const) {
    const model = catalog.find(m=>m.id===id);
    if (!model || model.contextWindow!==window || model.cost.input!==input || model.cost.output!==output || model.cost.cacheRead!==cached || model.cost.cacheWrite!==write) throw Error(`Pinned context or pricing mismatch: ${id}`);
    const tiers = model.cost.tiers ?? [];
    if (id === 'gpt-6.2-astra' ? tiers.length !== 1 || tiers[0].inputTokensAbove !== 272000 || tiers[0].input !== 16 || tiers[0].output !== 60 || tiers[0].cacheRead !== 0.8 || tiers[0].cacheWrite !== 20 : tiers.length !== 0) throw Error(`Pinned tier pricing mismatch: ${id}`);
  }
  return new schedules.ModelLadder(models, ladder);
}

export async function main(){
  process.umask(0o077);const local=paths(),raw:Parent=JSON.parse(process.env.PULSE_PARENT??'null');
  const parent={H:oid(raw.H),M:oid(raw.M),P:oid(raw.P)};check(parent.P===local.base && local.maxCases===0,'Wrong clean seed or control limit');
  const ac=new AbortController(),stop=()=>ac.abort();for(const e of ['SIGTERM','SIGINT'])process.once(e,stop);
  const resources:(()=>unknown|Promise<unknown>)[]=[];
  try{
    resources.push(acquire(local));check(await prepare(local,ac.signal)===parent.P && current(local)===0,'Refusing to resume an old factory');
    const p=await privateCampaignPaths(local,parent,ac.signal),collection=await openCollection(p);resources.push(()=>collection.close());
    const store=join(p.state,'theories','lib');mkdirSync(store,{recursive:true,mode:0o700});
    const library={dir:store,entries:await fetchLibrary(join(p.state,'publish-library'),store,ac.signal)};
    console.log(`Theory library: ${library.entries.length} modules from ${PUBLISH.label}`);
    const tracePath=join(p.state,'frontend.sqlite'),db=SqliteTracer.open(tracePath);resources.push(()=>db.close());
    const front=serveFactoryMonitor(tracePath);resources.push(()=>front.close());
    const rt:CampaignRuntime={paths:p,parent,library,collection,recorder:()=>undefined,signal:ac.signal,promote:async(w,t,patch)=>{rt.parent=await promotePrivateProof(p,rt.parent,w,t,patch,ac.signal);}};
    // A suspended checker lane restarts the whole service fresh (systemd Restart=always).
    const host=factoryHost(rt,code=>{process.exitCode=code;ac.abort();});
    const editor=await tools.ToolCollection.create(p.worktree,{policy:tools.LockPolicy,extend:async()=>({tools:recoveryTools(host.grant),close:async()=>{}})});resources.push(()=>editor.close());
    const reader=await tools.ToolCollection.create(p.worktree,{policy:tools.LockPolicy,extend:async()=>({tools:recoveryTools(host.snapshot,true),close:async()=>{}})});resources.push(()=>reader.close());
    const id=graph.NodeId.create,roles={ProofAuthor:['edit_proof','read_proof'],TargetGenerator:[],Supervisor:['read_proof']};
    const doc=syntax.parse(topology,{sourceName:'continuous.yml'});
    const x=await JuncoGraph.fromYaml(doc,{args:{cwd:p.worktree,context:host,collection,signal:ac.signal,tracers:[db],code:{Factory,Record},tools:new Map([[id('ProofAuthor'),editor],[id('Supervisor'),reader]]),agentOptions:new Map(Object.entries(roles).map(([role,activeToolNames])=>[id(role),{activeToolNames}]))},parameters:{scheduler:()=>schedules.strength((_s,n)=>n==='ProofAuthor'||n==='Supervisor'?'xhigh':'high',schedules.parallel()),ladder:await loadLadder(ac.signal)}});
    resources.push(()=>x.graph.close(),()=>host.close());
    for(const [role,names] of Object.entries(roles)){const m=x.graph.getNode(id(role))?.state;check(m instanceof agent.JuncoAgent && same(m.getTools().map(t=>t.name).sort(),[...names].sort()) && same(m.getActiveTools().map(t=>t.name).sort(),[...names].sort()),`Unapproved ${role} tools`);}
    rt.trace=e=>{for(const t of x.graph.tracers)t.process?.(x.graph,id('Factory'),e);};
    // The sink exposes a pull API; the tracer has already seen these messages. Do not retain the entire run twice.
    const ack=host.acknowledge.bind(host);host.acknowledge=e=>{x.graph.sink.drain(m=>check(m.id==='round-verdict','Unexpected streaming output'));ack(e);};
    x.graph.source.enqueue({messages:new Map([[graph.EdgeId.create('start'),(['certificates','checker'] as const).map(l=>laneCard(l,host.running(l)))]]),values:new Map()});
    console.log(`Continuous private proof factory: http://0.0.0.0:3000/ state=${p.state} parent=${parent.P}`);
    await x.run({signal:ac.signal});check(ac.signal.aborted,'Unexpected continuous graph quiescence');
  }catch(error){if(!ac.signal.aborted)throw error;}
  finally{ac.abort();const errors=[];for(const close of resources.reverse())try{await close();}catch(e){errors.push(e);}for(const e of ['SIGTERM','SIGINT'])process.off(e,stop);if(errors.length)throw new AggregateError(errors,'Factory close');}
}
if(import.meta.main)await main();
