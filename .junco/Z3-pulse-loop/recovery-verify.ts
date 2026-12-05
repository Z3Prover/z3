import { execFile } from 'node:child_process';
import { createHash } from 'node:crypto';
import { createReadStream } from 'node:fs';
import { lstat, mkdir, readFile, readdir, realpath, writeFile } from 'node:fs/promises';
import { basename, dirname, isAbsolute, join } from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import { analyze, EvaluationConfigError, evaluatorIdentity, FstarCheckpointTimeout, must, prCandidateFailure, regress, type Run, validatePatch } from './evaluation.ts';
import { check, digest, oid } from './publication.ts';
import { beginRecovery, type Recovery } from './recovery.ts';
import type { Paths } from './state.ts';

export type RecoveryResult = { status:'verified'|'rejected'; patch:string; tree:string; out:string; reason:string; tested:number; ciPass:boolean; stderr?:string };
class CandidateRejection extends Error {}
function candidateCheck(ok:unknown,reason:string):asserts ok { if(!ok)throw new CandidateRejection(reason); }
const retries=new WeakMap<RecoveryResult,{seal:string;seed:boolean;cold:boolean}>();
const modulePath=/^fstar\/Z3[A-Za-z0-9_]+\.fst$/;
const hash=/^[0-9a-f]{64}$/;
const treeEntry=(file:string,bytes:Buffer)=>`100644 blob ${createHash('sha1').update(`blob ${bytes.length}\0`).update(bytes).digest('hex')}\t${file}\n`;
const save=(path:string,data:unknown)=>writeFile(path,JSON.stringify(data,null,2)+'\n',{flag:'wx',mode:0o600});
const git=(cwd:string,signal:AbortSignal|undefined,...args:string[])=>must(['/usr/bin/git','--no-optional-locks','-c','core.hooksPath=/dev/null','-c','core.fsmonitor=false','-c','gc.auto=0','-c','protocol.allow=never','-c','protocol.file.allow=always','-c','credential.helper=',...args],{cwd,signal});

// Diagnostic context only. The independent verifier uses the compiler's ranges, not indentation.
export function recoveryLemma(source:string,file:string,name:string,line:number) {
  const lines=source.split('\n'), mod=basename(file,'.fst');
  check(modulePath.test(file) && lines.some(s=>s.trim()===`module ${mod}`) && Number.isSafeInteger(line) && line>0 && line<=lines.length,'Invalid proof module or diagnostic range');
  let start=line-1;
  const binding=/^(?:let(?:\s+rec)?|and)\s+([a-z][\w']*)\b/;
  while(start>=0 && !binding.test(lines[start]!))--start;
  check(start>=0 && `${mod}.${binding.exec(lines[start]!)![1]}`===name,'Diagnostic not in the named implementation');
  let end=start+1;while(end<lines.length && !/^\S/.test(lines[end]!))++end;
  const text=lines.slice(start,end).join('\n').trimEnd();
  const first=lemmaBody(text);
  check(line<=end && lines.slice(start,line).join('\n').slice(first).trim(),'Diagnostic is outside the proof body');
  return text;
}

async function regular(path:string) {
  const s=await lstat(path);
  check(s.isFile() && s.uid===process.getuid!() && s.nlink===1 && await realpath(path)===path,'Aliased or nonregular recovery file');
  return s;
}
async function reservation(p:Paths,r:Recovery,entries:string[]) {
  const {source,...binding}=r, marker=join(r.dir,'request.json');
  const root=join(p.state,'proof-recovery',oid(r.H),oid(r.M),oid(r.P),'direct-edit'),name=basename(r.dir);
  check(p.reviewedUpstream===r.M && hash.test(r.evaluator) && r.dir===join(root,name) && (name===r.evaluator || name.startsWith(r.evaluator+'-') && hash.test(name.slice(65))) && modulePath.test(r.file),'Unbound private proof verifier');
  const s=await lstat(r.dir);
  check(s.isDirectory() && s.uid===process.getuid!() && (s.mode&0o777)===0o700 && await realpath(r.dir)===r.dir &&
    !((await regular(marker)).mode&0o077) && isDeepStrictEqual(JSON.parse(await readFile(marker,'utf8')),{...binding,sourceSha256:digest(source)}),'Missing proof recovery reservation');
  check(isDeepStrictEqual((await readdir(r.dir)).sort(),entries),'Recovery workspace not prepared, already used, or contains other evidence');
}

// Source tools never touch .git. Seal its entire inventory, including config, refs, index flags,
// object store, and redirections, before permitting any Git invocation on the edited checkout.
async function gitSeal(root:string) {
  const h=createHash('sha256');
  async function visit(path:string) {
    const s=await lstat(path,{bigint:true});
    check(s.uid===BigInt(process.getuid!()) && (s.isDirectory() || s.isFile() && s.nlink===1n),'Foreign recovery Git metadata');
    h.update(JSON.stringify([path.slice(root.length),String(s.dev),String(s.ino),String(s.mode),String(s.ctimeNs),String(s.size)]));
    if(s.isDirectory())for(const name of (await readdir(path)).sort())await visit(join(path,name));
  }
  const s=await lstat(root);
  check(s.isDirectory() && s.uid===process.getuid!() && (s.mode&0o777)===0o700 && await realpath(root)===root,'Aliased recovery checkout');
  await visit(join(root,'.git'));return h.digest('hex');
}

type ProofCheckout = Pick<Recovery,'dir'|'H'|'M'|'P'>;
export async function prepareProofCheckout(p:Paths,r:ProofCheckout,signal?:AbortSignal) {
  const w=join(r.dir,'candidate');
  check((await git(p.repo,signal,'rev-parse',`refs/pulse/parents/${oid(r.H)}/${oid(r.M)}`)).trim()===oid(r.P),'Retained proof parent changed');
  await mkdir(w,{mode:0o700}); // Exclusive even after interrupted preparation.
  await git(w,signal,'init','--template=','-q');
  await git(w,signal,'-c','fetch.unpackLimit=1','fetch','--depth=1','--no-tags','--no-recurse-submodules','--',p.repo,r.P);
  await git(w,signal,'switch','--no-overwrite-ignore','--detach',r.P);
  check((await git(w,signal,'rev-parse','--show-toplevel','--absolute-git-dir','HEAD')).trimEnd()===`${w}\n${w}/.git\n${r.P}` &&
    (await readFile(join(w,'.git/HEAD'),'utf8'))===`${r.P}\n` && !await git(w,signal,'remote') && !await git(w,signal,'for-each-ref') &&
    !await git(w,signal,'status','--porcelain','--ignored','--untracked-files=all'),'Expected a clean detached private candidate with no refs/remotes');
  return {parent:r.P,git:await gitSeal(w)};
}

export async function prepareRecovery(p:Paths,r:Recovery,signal?:AbortSignal):Promise<void> {
  await reservation(p,r,['request.json']);
  const entry=await git(p.repo,signal,'ls-tree',r.P,'--',r.file);
  check(entry===await git(p.repo,signal,'ls-tree',r.M,'--',r.file) && /^100644 blob [0-9a-f]{40}\t/.test(entry),'Failing file not inherited unchanged');
  const prepared=await prepareProofCheckout(p,r,signal);
  const path=join(r.dir,'candidate',r.file);await regular(path);const bytes=await readFile(path);
  check(entry===treeEntry(r.file,bytes) && recoveryLemma(bytes.toString(),r.file,r.name,r.line)===r.source,'Wrong immutable failed proof source');
  await save(join(r.dir,'prepared.json'),prepared);
}

type Span = [number,number];
type Declaration={start:number;def:number;end:number};
type ParserPaths = Pick<Paths,'worktree'|'fstarExe'>;

function commentEnd(text:string,pos:number) {
  const tokens=/\(\*|\*\)/g;tokens.lastIndex=pos+2;
  for(let depth=1;depth;){const m=tokens.exec(text);check(m,'Unclosed proof comment');depth+=m[0]==='(*'?1:-1;}
  return tokens.lastIndex;
}
// Return the end of one indivisible piece of trivia, or pos for an active token.
function triviaEnd(text:string,pos:number) {
  const c=text[pos];
  if(c===' ' || c==='\t' || c==='\n')return pos+1;
  if(text.startsWith('\r\n',pos))return pos+2;
  if(text.startsWith('(*',pos))return commentEnd(text,pos);
  if(text.startsWith('//',pos) && !text.startsWith('// IN F*:',pos)){
    const end=text.indexOf('\n',pos+2);return end<0?text.length:text[end-1]==='\r'?end-1:end;
  }
  return pos;
}
// Segment is parse-only. It neither admits the input nor runs any tactic from it.
async function segments(p:ParserPaths,file:string,codes:string[],signal?:AbortSignal):Promise<Declaration[][]> {
  const packet=(id:string,query:string,args:object)=>JSON.stringify({'query-id':id,query,args})+'\n';
  const {promise,resolve,reject}=Promise.withResolvers<string>();
  const child=execFile(p.fstarExe,['--ide',basename(file)],{cwd:dirname(join(p.worktree,file)),signal,timeout:60_000,maxBuffer:8*1024*1024,env:{PATH:'/usr/bin:/bin',HOME:'/nonexistent',LC_ALL:'C'}},(e,out)=>e?reject(e):resolve(out));
  child.stdin!.on('error',()=>{});child.stdin!.end(codes.map((code,i)=>packet(String(i),'segment',{code})).join('')+packet('done','exit',{}));
  const replies=(await promise).trim().split('\n').map(l=>JSON.parse(l)).filter(v=>v.kind==='response' && v['query-id']!=='done');
  check(replies.length===codes.length,'Incomplete F* parser responses');
  return codes.map((code,i)=>{
    const r=replies[i], lines=code.split('\n'), starts:number[]=[];let at=0;
    for(const s of lines){starts.push(at);at+=s.length+1;}
    function offset([line,col]:Span) {
      check(Number.isInteger(line) && line>0 && line<=lines.length && Number.isInteger(col) && col>=0,'Invalid F* source range');
      const chars=Array.from(lines[line-1]!);check(col<=chars.length,'F* source range outside line');
      return starts[line-1]!+chars.slice(0,col).join('').length;
    }
    check(r['query-id']===String(i),'Mismatched F* parser response');
    candidateCheck(r.status!=='failure','F* parser rejected declaration or proof body');
    check(r.status==='success' && Array.isArray(r.response.decls),'Invalid F* parser response');
    let prev=0;
    return r.response.decls.map(({def_range}:{def_range:{beg:Span;end:Span}}):Declaration=>{
      const a=offset(def_range.beg),b=offset(def_range.end);check(prev<=a && a<b,'Overlapping F* declaration ranges');
      // F* starts a qualified let's def_range at "let", omitting even "private".
      // Attach every non-trivia prefix to its declaration; it cannot migrate onto a helper.
      let start=prev;
      while(start<a){const end=triviaEnd(code,start);if(end===start)break;check(end<=a,'F* range splits proof trivia');start=end;}
      prev=b;return {start,def:a,end:b};
    });
  });
}

// Only tokenize changed declarations. Other modules, comments, strings and declarations are opaque.
function masked(text:string,compareLiterals=false) {
  // The pinned lexer treats "// IN F*:" as active code, not a comment.
  candidateCheck(!text.includes('// IN F*:') && !/\r(?!\n)|[\u0085\u2028\u2029]/.test(text),'Unsupported proof directive or line separator');
  const tokens=/\(\*|\*\)|\/\/[^\n]*|"(?:\\[\s\S]|[^"\\])*"|'(?:\\[^\n]|[^'\\\n])'/g;
  let result='',pos=0;
  for(let m=tokens.exec(text);m;m=tokens.exec(text)){
    const t=m[0],start=m.index;let end=tokens.lastIndex;
    candidateCheck(t!=='*)','Unbalanced proof comment');
    if(t==='(*'){
      tokens.lastIndex=end=commentEnd(text,start);
    }
    let blank=text.slice(start,end).replace(/[^\n]/g,' ');
    if(t.startsWith('"') || t.startsWith("'"))blank=compareLiterals?`~${Buffer.from(t).toString('hex')}~`:'~'+blank.slice(1);
    result+=text.slice(pos,start)+blank;pos=end;
  }
  return result+text.slice(pos);
}

function lemmaBody(member:string) {
  const code=masked(member);
  const start=/^(?:(?:private|noextract|inline_for_extraction)\s+)*(?:let(?:\s+rec)?|and)\s+([a-z_][\w']*)(?=[\s:(#])/.exec(code);
  candidateCheck(start && start[1]!=='_','Changed declaration is not a named proof implementation');
  let pos=start[0].length;
  function argumentsUntil(stop:string,atom:RegExp,allowPatterns:boolean) {
    while(pos<code.length){
      if(/\s/.test(code[pos]!)){++pos;continue;}
      if(code[pos]===stop)return;
      const open=code[pos]!;
      if(open==='(' || allowPatterns && open==='['){
        const close=open==='('?')':']';let depth=0;
        do{candidateCheck(pos<code.length,'Unclosed proof signature');const c=code[pos++]!;if(c===open)depth++;else if(c===close)depth--;}while(depth);
      }else{
        const word=atom.exec(code.slice(pos));candidateCheck(word,'Unsupported explicit proof signature');pos+=word[0].length;
      }
    }
  }
  argumentsUntil(':',/^#?[a-z_][\w']*/,false);
  const effect=/^:\s*(?:FStar\.Pervasives\.)?Lemma\b/.exec(code.slice(pos));
  candidateCheck(effect,'Changed declaration is not an explicit Lemma');pos+=effect[0].length;
  argumentsUntil('=',/^(?:[A-Za-z_][\w']*\.)*[A-Za-z_][\w']*/,true);
  candidateCheck(code[pos]==='=' && !/[!$%&*+./:<=>?@^|~-]/.test(code[pos+1]??'') && code.slice(pos+1).trim(),'Expected a literal implemented Lemma signature');
  return pos+1;
}

function members(group:string) {
  const cuts=[0,...Array.from(masked(group).matchAll(/^and\b/gm),m=>m.index!).filter(i=>i>0),group.length];
  return cuts.slice(1).map((end,i)=>group.slice(cuts[i],end));
}
const unsafe=/\b(?:\w*admit\w*|assume|sorry|magic|unsafe\w*|unchecked\w*|believe_me|expect_failure|set_(?:options|vconfig)|with_(?:options|vconfig)|launch_process|t_smt_sync|lax_on|__SOURCE_FILE__)\b|(?:~>|``|%splice|\[\s*[@%]|#(?:lang|line|(?:set|reset|push|pop)-options)|--(?:lax|admit|load|unsafe|warn_error|no_check))|\b(?:Unsafe|Compiler|Dyn|Reflection|Stubs)\s*\./i;

function safeProofTerm(text:string) {
  const code=masked(text);
  // Stop at the guard: its expressions (unlike wildcard patterns) cannot contain holes.
  const terms=code.replace(/(?:\||\bwith\b)[ \t\w'.(),;:[\]]+?(?=->|\bwhen\b)/g,s=>/(?<!:):(?!:)/.test(s)?s:s.replace(/\b_\b/g,'p'));
  candidateCheck(!unsafe.test(code) && !/\b_\b|\?\w+/.test(terms),'Unsafe marker, option or hole in proof');
}

// A test can put its entire obligation in its body, even when its type is only Lemma True.
// Closed, sequenced proof steps cannot rebind its names or move its assertions under a guard.
function keepTestBody(original:string,updated:string) {
  const prior=original.trim(),next=updated.trim();
  if(prior==='()')return;
  const reason='Keep the original test body; prepend (proof_step); or assert (fact);';
  const code=masked(next);
  candidateCheck(next.endsWith(prior) && code.endsWith(masked(prior)),reason);
  const prefix=code.slice(0,next.length-prior.length).trim();
  const step=/\s*(?:assert(?:_norm)?\s*)?\(/y,semi=/\s*;/y;
  for(let pos=0;pos<prefix.length;){
    step.lastIndex=pos;candidateCheck(step.test(prefix),reason);
    pos=step.lastIndex;
    for(let depth=1;depth;){
      candidateCheck(pos<prefix.length,reason);
      const c=prefix[pos++];if(c==='(')++depth;else if(c===')')--depth;
    }
    semi.lastIndex=pos;candidateCheck(semi.test(prefix),reason);pos=semi.lastIndex;
  }
}

function* trivia(text:string) {
  for(let pos=0;pos<text.length;){
    const end=triviaEnd(text,pos);check(end>pos,'Non-trivia outside proof declaration');
    yield text.slice(pos,end);pos=end;
  }
}
function checkGap(original:string,preceding:string[],last:string) {
  if(!preceding.length){candidateCheck(original===last,'Source outside a declaration changed');return;}
  const old=[...trivia(original)];let kept=0;
  for(const [i,gap] of [...preceding,last].entries()){
    candidateCheck(!gap.includes('// IN F*:') && !/\r(?!\n)|[\u0085\u2028\u2029]/.test(gap),'Unsupported inserted trivia');
    const tokens=[...trivia(gap)],count=Math.min(tokens.length,old.length-kept);
    if(i===0){while(kept<count && tokens[kept]===old[kept])++kept;}
    else if(i===preceding.length){
      const offset=tokens.length-(old.length-kept);
      candidateCheck(offset>=0 && old.slice(kept).every((t,j)=>tokens[offset+j]===t),'Insertion removed or split original proof trivia');
    }else if(count){
      // Only trivia touching a helper may be removed. Between helpers retain one
      // contiguous run; find the longest prefix of remaining old tokens in linear time.
      const fallback=new Uint32Array(count);
      function advance(n:number,token:string){
        while(n && token!==old[kept+n])n=fallback[n-1]!;
        return token===old[kept+n]?n+1:0;
      }
      for(let j=1;j<count;j++)fallback[j]=advance(fallback[j-1]!,old[kept+j]!);
      let n=0,best=0;
      for(const t of tokens){n=advance(n,t);best=Math.max(best,n);if(best===count)break;}
      kept+=best;
    }
  }
}

const identifiers=(source:string)=>source.matchAll(/[A-Za-z_][\w']*/g);
/** Read the immutable registered source and consumer blobs, never the author's checkout. */
export async function checkParentHelperNames(repo:string,parent:string,names:readonly string[],signal?:AbortSignal) {
  if(!names.length)return;
  oid(parent);
  const manifest=JSON.parse(await git(repo,signal,'cat-file','blob',`${parent}:fstar/tools/checker_modules.json`));
  const wanted=new Set(names);
  for(const file of new Set<string>([...manifest.modules,...manifest.tests,...manifest.cherry_modules])){
    check(/^Z3[A-Za-z0-9_.-]+\.fsti?$/.test(file),'Invalid registered proof source');
    const source=await git(repo,signal,'cat-file','blob',`${parent}:fstar/${file}`);
    for(const [id] of identifiers(source))candidateCheck(!wanted.has(id),'Helper name already appears in immutable proof sources');
  }
}

/** Compare original and edited syntax; the on-disk source is never generated from these fragments. */
export async function checkProofBodies(p:ParserPaths,file:string,before:string,after:string,signal?:AbortSignal,registeredTest=false):Promise<readonly string[]> {
  // Disallow source-location remapping or parser extensions before asking for source ranges.
  const mapping=/^\s*#(?:line|lang)\b|```/m;
  for(const source of [before,after])if(mapping.test(source))candidateCheck(!mapping.test(masked(source)),'Unsupported source mapping or syntax extension');
  const [old,newer]=await segments(p,file,[before,after],signal);
  const probes:string[]=[],added=new Set<string>();let changed=false,a=0,b=0,i=0,preceding:string[]=[];
  let originalNames:Set<string>|undefined;
  for(const {start:u,def,end:v} of newer!){
    const gap=after.slice(b,u),updated=after.slice(u,v);b=v;
    const expected=old![i],original=expected && before.slice(expected.start,expected.end);
    if(newer!.length>old!.length && updated!==original){
      const name=/^(?:private\s+)?let(?:\s+rec)?\s+([a-z_][\w']*)(?=[\s:(#])/.exec(masked(updated))?.[1];
      if(name){
        originalNames??=new Set(Array.from(identifiers(before),m=>m[0]));
        if(!originalNames.has(name)){
          candidateCheck(!added.has(name) && members(updated).length===1,'Duplicate or mutual helper lemma');
          const n=lemmaBody(updated);safeProofTerm(updated.slice(0,n));safeProofTerm(updated.slice(n));
          probes.push(updated,`val pulse_proof_term : (${updated.slice(n)}\n)`);
          preceding.push(gap);added.add(name);continue;
        }
      }
    }
    candidateCheck(expected && original!==undefined,'Unexpected proof declaration or helper name collision');
    checkGap(before.slice(a,expected.start),preceding,gap);preceding=[];a=expected.end;++i;
    if(original===updated)continue;
    candidateCheck(before.slice(expected.start,expected.def)===after.slice(u,def),'Original proof qualifiers changed');
    const prev=members(before.slice(expected.def,expected.end)),next=members(after.slice(def,v));
    candidateCheck(prev.length===next.length,'Changed mutual proof membership');
    for(let j=0;j<prev.length;j++){
      const left=prev[j]!,right=next[j]!;
      // Each split must itself parse as a complete declaration, not a nested local let/and.
      if(prev.length>1)for(const member of new Set([left,right]))probes.push(member.replace(/^and\b/,'let rec').trimEnd());
      if(left===right)continue;
      const n=lemmaBody(left);
      candidateCheck(left.slice(0,n)===right.slice(0,lemmaBody(right)),'Original proof signature changed');
      const body=right.slice(n);safeProofTerm(body);
      if(registeredTest)keepTestBody(left.slice(n),body);
      // A val annotation takes a single term, unlike a let-rec RHS which can smuggle in "and".
      for(const rhs of [left.slice(n),body])probes.push(`val pulse_proof_term : (${rhs}\n)`);
      if(masked(left.slice(n),true).replace(/\s/g,'')!==masked(body,true).replace(/\s/g,''))changed=true;
    }
  }
  candidateCheck(i===old!.length,'Missing original proof declaration');
  checkGap(before.slice(a),preceding,after.slice(b));
  candidateCheck(changed || added.size,'No proof body edit or new helper');
  const parsed=await segments(p,file,probes,signal);
  for(const [i,spans] of parsed.entries())candidateCheck(spans.length===1 && spans[0]!.start===0 && spans[0]!.end===probes[i]!.length,'F* parser did not confirm a single declaration/body');
  return [...added];
}
export { CandidateRejection, candidateCheck, segments, masked, lemmaBody, safeProofTerm, checkGap, members };

export function recoveryBuildDiagnostic(log:string) {
  const plain=log.replace(/\x1b\[[0-9;]*[A-Za-z]/g,''),m=/^\* Error (\d+) at (Z3\w+\.fst)\((\d+),\d+-\d+,\d+\):/m.exec(plain);
  if(!m)return 'See after/build.log for the failed checker build';
  const error=plain.slice(m.index).split(/^\* Error /m).at(1)??'';
  const proof=/^(Z3\w+\.[\w']+), profiled FStarC\.TypeChecker\.Tc\.process_one_decl:/m.exec(error)?.[1];
  const goal=/^\s*- Failed to prove:\s*([^\r\n]{1,512})\s*$/m.exec(error)?.[1]?.trim();
  return `F* Error ${m[1]} at fstar/${m[2]}:${m[3]}${proof?.startsWith(m[2]!.slice(0,-4)+'.')?' in '+proof:''}${goal && /^[\x20-\x7e]+$/.test(goal) && !/https?:|\/home\/|\/btrfs\//.test(goal)?'; failed to prove: '+goal:''}${error.includes('The SMT query timed out')?' (SMT query timed out)':''}`;
}

export type ProofFiles = Record<string,{originalSha256:string;candidateSha256:string}>;
export async function stageProofCheckout(p:Paths,r:ProofCheckout,allowEmpty:boolean,signal?:AbortSignal) {
  const w=join(r.dir,'candidate'),prepared=join(r.dir,'prepared.json');await regular(prepared);
  check(isDeepStrictEqual(JSON.parse(await readFile(prepared,'utf8')),{parent:r.P,git:await gitSeal(w)}),'Recovery Git metadata changed (HEAD, refs, config, objects or index)');
  check((await git(p.repo,signal,'rev-parse',`refs/pulse/parents/${oid(r.H)}/${oid(r.M)}`)).trim()===oid(r.P),'Retained proof parent changed');
  candidateCheck(!await git(w,signal,'ls-files','--others','-z'),'Unexpected untracked or ignored recovery file');
  const paths=(await git(w,signal,'diff','--no-renames','--no-ext-diff','--no-textconv','--name-only','-z',r.P,'--')).split('\0').filter(Boolean);
  candidateCheck(paths.length || allowEmpty,'No proof files edited');
  const manifest=JSON.parse(await git(p.repo,signal,'cat-file','blob',`${r.P}:fstar/tools/checker_modules.json`));
  const changes:{file:string;before:string;after:string}[]=[],files:ProofFiles={};
  for(const file of paths){
    const name=basename(file);
    candidateCheck(modulePath.test(file) && (manifest.modules.includes(name) || manifest.tests.includes(name)),'Only existing registered F* proof modules may change');
    const path=join(w,file),s=await regular(path);
    candidateCheck(!(s.mode&0o111) && s.size<=4*1024*1024,'Changed mode or invalid proof input');
    const before=await git(p.repo,signal,'cat-file','blob',`${r.P}:${file}`),bytes=await readFile(path),after=bytes.toString();
    check(await git(w,signal,'ls-tree',r.P,'--',file)===treeEntry(file,Buffer.from(before)) && bytes.equals(Buffer.from(after)) && !after.includes('\0') && before!==after,'Invalid proof source bytes or parent mode');
    files[file]={originalSha256:digest(before),candidateSha256:digest(bytes)};changes.push({file,before,after});
  }
  if(paths.length)await git(w,signal,'add','--',...paths);
  const tree=oid((await git(w,signal,'write-tree')).trim());
  for(const {file,after} of changes)check(await git(w,signal,'cat-file','blob',`${tree}:${file}`)===after,'Staged proof differs from the edited file');
  const diff=await git(w,signal,'diff','--cached','--binary','--full-index','--no-renames','--no-ext-diff','--no-textconv',r.P,'--');
  const tests=new Set(paths.filter(file=>manifest.tests.includes(basename(file))));
  return {tree,diff,changes,files,tests};
}

export async function pinnedProofParser(p:Pick<Paths,'fstarExe'>) {
  if(!isAbsolute(p.fstarExe))throw new EvaluationConfigError('Pinned F* must use an absolute executable path');
  const h=createHash('sha256');for await(const block of createReadStream(p.fstarExe))h.update(block);
  if(h.digest('hex')!=='360741f618a1882b3bb6273afc98e7d564b76448c7a96b00d60c71c0d3abb46a')throw new EvaluationConfigError('Wrong proof parser: expected pinned F*');
}

export async function verifyRecovery(p:Paths,r:Recovery,signal?:AbortSignal,run?:Run,campaign?:{rejected:ReadonlySet<string>;infeasible:boolean}):Promise<RecoveryResult> {
  await reservation(p,r,['candidate','prepared.json','request.json']);
  const w=join(r.dir,'candidate'),out=join(r.dir,'after'),patch=join(r.dir,'attempt.patch'),q={...p,worktree:w,state:r.dir};
  await mkdir(out,{mode:0o700}); // Exclusive verification permission, before staging or running anything.
  const result:RecoveryResult={status:'rejected',patch:'',tree:'',out,reason:'',tested:0,ciPass:false};
  let files:ProofFiles={};
  let phase='checking recovery checkout',patchSha256='',buildSha256='',evidenceSha256='',detail='',counts:Record<string,number>={};
  let retry:'clean'|'seed'|undefined;
  let diagnostic='';
  try{
    const staged=await stageProofCheckout(p,r,false,signal);
    const {changes:sources,diff,tests}=staged;result.tree=staged.tree;files=staged.files;
    await writeFile(patch,diff,{flag:'wx',mode:0o600});result.patch=patch;patchSha256=digest(diff);
    if(campaign){
      candidateCheck(!campaign.infeasible,'ProofAuthor reported infeasibility');
      candidateCheck(!campaign.rejected.has(patchSha256) && !campaign.rejected.has(result.tree),'Repeated rejected proof patch or tree');
    }
    phase='checking proof boundaries';
    // Segment must use the same reviewed compiler as the strict evaluator, even on a red parent.
    await pinnedProofParser(p);
    const names:string[]=[];
    for(const {file,before,after} of sources)names.push(...await checkProofBodies(q,file,before,after,signal,tests.has(file)));
    await checkParentHelperNames(p.repo,r.P,names,signal);
    const checked=tests.size?{base:r.P,tree:result.tree,files:tests}:undefined;
    phase='validating protected candidate';await validatePatch(q,r.P,w,checked);
    check(await evaluatorIdentity(q,signal)===r.evaluator,'Proof verifier identity changed');
    const cache=campaign ? undefined : r.cache ?? join(r.out,'fstar-cache');
    phase='running strict candidate evaluation';const built=await regress(q,out,signal,run,cache,checked);
    phase='checking retained candidate evidence';const after=await analyze(q,out,r.P,signal);
    check(after.buildOk===built && after.sha===r.P && after.tree===result.tree && after.evaluator===r.evaluator,'Recovery analysis does not identify the tested tree');
    buildSha256=digest(await readFile(join(out,'build.json'))); // Includes the authenticated build.log digest even for a red build.
    result.tested=after.tested;counts=after.counts;evidenceSha256=after.evidenceSha256??'';
    const failure=prCandidateFailure(after);
    if(!built){
      const log=await readFile(join(out,'build.log'),'utf8');result.reason=recoveryBuildDiagnostic(log);
      if(campaign){
        // PowerShell forwards some F* errors on stdout; use the actual checked build log, not the stderr tail.
        const plain=log.replace(/\x1b\[[0-9;]*[A-Za-z]/g,''),at=plain.search(/^\* Error \d+ at Z3\w+\.fst\(/m);
        if(at>=0)diagnostic=plain.slice(at,at+4096).trimEnd();
      }
    }
    else if(failure || after.tested!==242)result.reason=failure??'Expected 242 independently attempted cases';
    else{check(hash.test(evidenceSha256),'Missing native case evidence');result.status='verified';result.ciPass=true;result.reason='Private proof repair passed strict verification and all 242 cases';}
    if(result.status==='rejected' && (built ? after.tested===242 && hash.test(evidenceSha256) : result.reason.startsWith('F* Error ')))retry='seed';
  }catch(error){
    signal?.throwIfAborted();
    if(error instanceof EvaluationConfigError)throw error;
    if(phase==='checking proof boundaries' && ['ENOENT','EACCES','ENOEXEC','ETXTBSY','ENOTDIR'].includes((error as NodeJS.ErrnoException)?.code??''))
      throw new EvaluationConfigError('Cannot launch pinned F* proof parser',{cause:error});
    detail=error instanceof Error?error.message:String(error);
    if(error instanceof FstarCheckpointTimeout){
      const log=await readFile(join(out,'build.log'),'utf8');
      let module: string|undefined;
      for(const match of log.matchAll(/^Verifying (Z3\w+\.fsti?)\r?$/gm))module=match[1];
      result.reason=module?`${error.message} while verifying ${module}`:error.message;
    }else result.reason=`Private proof repair rejected while ${phase}`;
    if(error instanceof CandidateRejection){retry='clean';result.reason+=`: ${detail}`;}
    if(error instanceof FstarCheckpointTimeout && phase==='running strict candidate evaluation')retry='seed';
  }
  const record={...result,pr:r.pr,H:r.H,M:r.M,P:r.P,evaluator:r.evaluator,failedOut:r.out,file:r.file,line:r.line,name:r.name,sourceSha256:digest(r.source),requestSha256:digest(JSON.stringify(r)),files,patchSha256,buildSha256,evidenceSha256,counts,detail,...(diagnostic && {diagnostic})};
  const bytes=JSON.stringify(record,null,2)+'\n';
  await writeFile(join(r.dir,'result.json'),bytes,{flag:'wx',mode:0o600});
  if(campaign)check(result.status==='verified' || retry,`${result.reason}: ${detail || 'no authenticated retryable proof failure'}`);
  if(retry)retries.set(result,{seal:digest(bytes),seed:retry==='seed',cold:!!campaign});
  signal?.throwIfAborted();return result;
}

export async function seedProofFiles(from:string,to:string,files:ProofFiles,signal:AbortSignal) {
  for(const [file,entry] of Object.entries(files)){
    signal.throwIfAborted();check(modulePath.test(file),'Invalid sealed proof file');
    const old=join(from,file),dest=join(to,file);await regular(old);await regular(dest);
    const data=await readFile(old);
    check(digest(data)===entry.candidateSha256 && digest(await readFile(dest))===entry.originalSha256,'Rejected edit or its immutable parent changed');
    await writeFile(dest,data,{signal});
  }
}

/** Only this live verifier can authorize one successor to its completed rejection. */
export async function nextRecovery(p:Paths,previous:Recovery,result:RecoveryResult,signal:AbortSignal):Promise<Recovery> {
  signal.throwIfAborted();
  const permit=retries.get(result);
  check(permit && result.status==='rejected' && !result.ciPass && result.out===join(previous.dir,'after'),'No matching live retryable proof rejection');
  await reservation(p,previous,['after',...(result.patch?['attempt.patch']:[]),'candidate','prepared.json','request.json','result.json']);
  const path=join(previous.dir,'result.json');await regular(path);
  const bytes=await readFile(path);check(digest(bytes)===permit.seal,'Private rejection record changed');
  const record=JSON.parse(bytes.toString());
  check(record.requestSha256===digest(JSON.stringify(previous)),'Rejected proof request changed');
  for(const key of ['status','tree','out','reason','tested','ciPass','patch'] as const)check(result[key]===record[key],'Private checkpoint verdict changed');
  if(result.patch){
    check(result.patch===join(previous.dir,'attempt.patch'),'Unbound rejected patch');
    await regular(result.patch);check(digest(await readFile(result.patch))===record.patchSha256,'Rejected patch changed');
  }
  let inventory='evidence.json';
  if(record.buildSha256){
    const meta=join(result.out,'build.json'),log=join(result.out,'build.log');await regular(meta);await regular(log);
    const build=await readFile(meta);check(digest(build)===record.buildSha256,'Rejected build record changed');
    const h=createHash('sha256');for await(const chunk of createReadStream(log,{signal}))h.update(chunk);
    check(h.digest('hex')===JSON.parse(build.toString()).build_log_sha256,'Rejected build log changed');
    if(JSON.parse(build.toString()).exit_code!==0)inventory='failed-build.json';
  }
  if(record.evidenceSha256){
    const evidence=join(result.out,inventory);await regular(evidence);
    check(digest(await readFile(evidence))===record.evidenceSha256,'Rejected corpus evidence changed');
  }
  check(await evaluatorIdentity(permit.cold?p:{...p,worktree:p.repo},signal)===previous.evaluator,'Proof verifier identity changed');
  const next={...previous,...(!permit.cold && {cache:join(result.out,'fstar-cache')}),dir:join(dirname(previous.dir),previous.evaluator+'-'+permit.seal),
    priorDiagnostic:(permit.seed?'Continues the policy-checked private edit. ':'Starts from the immutable parent; the rejected edit was not carried forward. ')+result.reason};
  signal.throwIfAborted();
  await beginRecovery(next); // Exclusive even after a crash or two simultaneous deliveries.
  retries.delete(result);
  await prepareRecovery(p,next,signal);
  if(permit.seed)await seedProofFiles(join(previous.dir,'candidate'),join(next.dir,'candidate'),record.files,signal);
  signal.throwIfAborted();return next;
}
