import { basename, isAbsolute } from 'node:path';
import { must } from './evaluation.ts';
import { check, digest, oid } from './publication.ts';
import { CandidateRejection, candidateCheck as requireEdit, checkGap, checkParentHelperNames, checkProofBodies, lemmaBody, masked, safeProofTerm, segments } from './recovery-verify.ts';
import { isPrivateCampaign, type Paths } from './state.ts';

// This is an object identity, not a configurable branch/checkout. All spans, headers,
// aliases, callers and old success expressions below are read from these reviewed bytes.
export const RULE_REFERENCE = '433f6dc34c1b92a9d3e4aa53fb5a7b9952788809';
const git=(p:Paths,signal:AbortSignal|undefined,...args:string[])=>must(['/usr/bin/git','--no-optional-locks','-c','protocol.allow=never',...args],{cwd:p.repo,signal,env:{GIT_NO_LAZY_FETCH:'1'}});
const blob=(p:Paths,rev:string,file:string,signal?:AbortSignal)=>git(p,signal,'cat-file','blob',`${oid(rev)}:${file}`);
const path=(mod:string)=>`fstar/${mod}.fst`;
const relational=['Z3UnifiedProof.relational_step','Z3UnifiedProof.lemma_relational_step_sound'];
const sorted=['Z3SortedProof.check_node_cached','Z3SortedProof.lemma_check_node_cached'];
type Site={mod:string;pred:string;proof:string;args:string;guard:string;test:string;callers:string[];suffix:string};
const site=(mod:string,pred:string,proof:string,args:string,guard:string,test:string,callers:string[],suffix=''):Site=>({mod,pred,proof,args,guard,test,callers,suffix});
/** A reviewed site that does not match the reference bytes is skipped, never adapted. */
class SiteMismatch extends Error {}
const sites=[
  site('Z3BooleanRewrite','boolean_search','lemma_boolean_search_sound','s t','get_sort s = bool_sort && get_sort t = bool_sort &&','Z3ResolutionProofCheckerTests',relational),
  site('Z3ConditionalRewrite','base_equivalent','lemma_base_equivalent_sound','s t','','Z3ResolutionProofCheckerTests',['Z3ConditionalRewrite.check','Z3ConditionalRewrite.lemma_check_sound','Z3ConditionalRewrite.equivalent','Z3ConditionalRewrite.lemma_equivalent_sound',...relational]),
  site('Z3BvAddNormalize','same_sum','lemma_equivalent','w a b','','Z3BvAddNormalizeTests',['Z3BvAddNormalize.equivalent','Z3BvAddNormalize.lemma_equivalent_sound',...relational]),
  site('Z3FiniteFieldLemma','equivalent','lemma_equivalent','a b','','Z3FiniteFieldLemmaTests',['Z3TheoryNormalize.equivalent','Z3TheoryNormalize.lemma_equivalent',...relational]),
  site('Z3SortedRealLinear','implied_equality','lemma_implied_equality','s facts a b',`if not (RL.real_primitive s) || L.length facts > 30 then false
  else if None? (arguments_budget 4096 (a :: b :: facts)) then false
  else get_sort a = A.real_s && get_sort b = A.real_s && D.scoped [] a && D.scoped [] b &&`,'Z3SortedProofTests',['Z3SortedProof.real_equality',...sorted]),
  site('Z3TheoryNormalize','consequence','lemma_consequence','facts conclusion','','Z3ResolutionProofCheckerTests',['Z3UnifiedProof.logical_step','Z3UnifiedProof.lemma_logical_step_sound','Z3UnifiedProof.checked_theory_lemma','Z3UnifiedProof.lemma_check_node_sound']),
  site('Z3SortedProof','consequence','lemma_consequence','s facts conclusion','D.scoped_args [] facts && D.scoped [] conclusion && get_sort conclusion = bool_sort &&','Z3SortedProofTests',sorted),
];
// Edit sites at a feat/fstar-independent-proof-checker reference (the private factory's upstream).
const sortedSites=[
  site('Z3NnfReplay','rewrite_ok','lemma_rewrite_at','lhs rhs','','Z3NnfReplayTests',['Z3SortedProof.sorted_rewrite','Z3SortedProof.lemma_sorted_rewrite',...sorted]),
  site('Z3SortedProof','consequence','lemma_consequence','s facts conclusion','D.scoped_args [] facts &&\n  (let scoped = D.scoped [] conclusion in\n   scoped && get_sort conclusion = bool_sort &&','Z3SortedProofTests',sorted,')'),
  sites.find(s=>s.mod==='Z3SortedRealLinear')!,
];
export type RuleHook={hook:string;module:string;tests:string[];signature:string;lemma:string;contract:string;guard:string;success:string;operations:string[];callers:{name:string;sha256:string;referenceSha256:string;signature:string}[];reference:string;policySha256:string;editForm:string};
export type RuleChange={file:string;before:string;after:string};
const policy='Replace the final success expression E only with ((E) || (fresh_recognizer ARGS)), keeping E byte-for-byte. Insert explicitly typed private let helpers before the hook. Prefix fresh helper and test names with pulse_ or rule_. Call the recognizer with the original arguments in order. Pattern variables use rule_local_ names. Use only structural AST, list and arithmetic operations. Keep the linked lemma signature. Append two fresh let tests () : Lemma (FULLY.QUALIFIED.hook closed_arguments) = assert_norm (FULLY.QUALIFIED.hook closed_arguments), using not (FULLY.QUALIFIED.hook closed_arguments) for the nonmatch.';
const nameOf=(text:string)=>/^(?:private\s+)?let\s+(?:rec\s+)?([a-z][\w']*)(?=[\s:(#])/.exec(text)?.[1];
const freshName=/^(?:pulse|rule)_(?!local_)[a-z]\w*$/;
const words=(s:string)=>s.match(/[A-Za-z_][\w']*(?:(?:\?\.|\.)[A-Za-z_][\w']*)*\??/g)??[];
const norm=(s:string)=>s.trim().replace(/\s+/g,' ');
type Span={start:number;def:number;end:number};
type Src={text:string;spans:Span[]};
function decl(src:Src,name:string) {
  const ds=src.spans.filter(d=>nameOf(src.text.slice(d.def,d.end))===name);
  if(ds.length!==1)throw new SiteMismatch(`Missing or ambiguous reviewed declaration ${name}`);
  return src.text.slice(ds[0]!.start,ds[0]!.end);
}
// The declaration is header + guard + success + suffix; only the success expression may be extended.
function parts(s:Site,source:string) {
  const header=/^let [a-z_]+\s+[^=]+?: bool =\s*/.exec(source)?.[0];
  if(!header || nameOf(header)!==s.pred)throw new SiteMismatch('Missing reviewed predicate header');
  const body=source.slice(header.length).trimEnd();
  if(!body.startsWith(s.guard) || !body.endsWith(s.suffix) || body.length<s.guard.length+s.suffix.length)throw new SiteMismatch('Reviewed guard or suffix no longer matches the reference declaration');
  const rest=body.slice(s.guard.length,body.length-s.suffix.length),success=rest.trim();check(success,'Empty reviewed success expression');
  const start=header.length+s.guard.length+rest.length-rest.trimStart().length;
  return {header:header.trimEnd(),prefix:source.slice(0,start),success,suffixText:source.slice(start+success.length)};
}
const middle=(text:string,prefix:string,suffix:string)=>text.slice(prefix.length,text.length-suffix.length);

// Every executable identifier must denote a parameter, a fresh local binding, another
// checked private helper, or one of these reviewed pure operations. No module lookup,
// user-defined operators, tactic, reflection, case/file names or runtime entry points.
const pure=new Set(`true false not if then else match with when Some None App Var Quantifier Some? None? Cons? Nil? true_expr false_expr get_sort bool_sort mk_not_expr mk_eq_expr D.scoped D.scoped_args L.length L.mem op_not op_and op_or op_eq op_ite op_implies`.split(' '));
const structural:Record<string,string>={
  Z3BooleanRewrite:'native_bool_op reflexive_equality connective_app Conjunction Disjunction B.BNot B.BNary B.And B.Or',
  Z3ConditionalRewrite:'condition unit_fold',
  Z3BvAddNormalize:'own_width common_width add_width BV.numeral BV.bv_sort BV.op_add',
  Z3FiniteFieldLemma:'ff_sort numeral operation eq_parts ite_eq_parts conjunction_parts shared_modulus op_ff_num op_ff_add op_ff_mul op_ff_neg op_ff_bitsum',
  Z3SortedRealLinear:'real_equation equality_bound A.real_s',
  Z3TheoryNormalize:'constructor_term constructor_replacement constructor_premise',
  Z3SortedProof:'equations known_equal int_equation negated bound branch_literal complement disjuncts',
  Z3NnfReplay:'',
};
const types='(?:(?:list|option)\\s+)*(?:bool|expr|int|nat|pos|sort|func_decl|S\\.checked_schema)';
const binder=`\\(\\s*([a-z][\\w]*(?:\\s+[a-z][\\w]*)*)\\s*:\\s*(${types})\\s*\\)`;
const helperHeader=new RegExp(`^private\\s+let\\s+(rec\\s+)?([a-z][\\w]*)\\s*((?:${binder}\\s*)+)\\s*:\\s*(?:Tot\\s+)?(${types})\\s*(?:\\(decreases\\s+([a-z][\\w]*)\\))?\\s*=`);
function executable(text:string,params:Set<string>,helpers:Set<string>,operations:Set<string>) {
  const code=masked(text);safeProofTerm(text);
  const tokens=/\s+|[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*\??|[0-9]+|[()[\];,]|[%=<>+*|:&\-]+/gy;
  for(let i=0;i<code.length;){tokens.lastIndex=i;const t=tokens.exec(code)?.[0];requireEdit(t,'Unsupported executable token');i=tokens.lastIndex;
    if(/^[A-Za-z_]/.test(t))requireEdit(t==='_' || operations.has(t) || params.has(t) || helpers.has(t) || /^rule_local_[a-z][\w]*$/.test(t),'Unreviewed operation in recognizer: '+t);
    else if(/^[%=<>+*|:&\-]/.test(t))requireEdit(/^(?:&&|\|\||->|::|<>|<=|>=|[%=<>+*|\-])$/.test(t),'Unreviewed executable operator: '+t);
  }
  // Match binding is the only way to introduce a local. Do not shadow a helper or a parameter.
  for(const [,pat] of code.matchAll(/(?:(?<!\|)\|(?!\|)|\bwith\b)\s*([^|]*?)(?=\bwhen\b|->)/g)){
    const ids=words(pat!);for(const id of ids)requireEdit(id==='_' || /^[A-Z]/.test(id) || id==='true' || id==='false' || /^rule_local_[a-z][\w]*$/.test(id),'Recognizer pattern shadows a name');
  }
}
function probeTerm(term:string){return `val pulse_rule_term : (${term}\n)`;}
async function probe(p:Paths,file:string,codes:string[],signal?:AbortSignal) {
  if(!codes.length)return;
  const parsed=await segments(p,file,codes,signal);
  for(const [i,spans] of parsed.entries())requireEdit(spans.length===1 && spans[0]!.start===0 && spans[0]!.end===codes[i]!.length,'F* did not parse a single rule term/declaration');
}
function proofTerm(text:string,allowed:Set<string>) {
  safeProofTerm(text);const code=masked(text);
  requireEdit(!/[~`"$!]|\b(?:by|synth|splice|letop|open|include|module|push_options|pop_options|ascribed|reify|reflect|calc|quote|unquote)\b/.test(code),'Unsupported proof syntax or effect');
  // Only names taken from actual reference source are in scope. Extra local proof
  // binders have a separate fresh namespace; no arbitrary qualified library calls.
  for(const w of words(code))requireEdit(allowed.has(w) || /^rule_local_[a-z][\w]*$/.test(w),'Unreviewed name in proof: '+w);
  const punctuation=code.replace(/[A-Za-z_][\w']*(?:(?:\?\.|\.)[A-Za-z_][\w']*)*\??/g,' ');
  requireEdit(!/[^0-9\s(),;:[\]{}#|=<>+*/\\&?%@\-]/.test(punctuation),'Unreviewed proof operator or split qualified name');
}
function extension(s:Site,next:string,previous:string):string[] {
  // Require parentheses around the *whole* disjunction: `guard && (old) || new` is not safe.
  const calls:string[]=[];let end=next.length,start=0;
  const tail=new RegExp(`^\\)\\s*\\|\\|\\s*\\(\\s*([a-z][\\w]*)\\s+${s.args.split(' ').join('\\s+')}\\s*\\)\\s*\\)$`);
  while(end-start>previous.length){
    requireEdit(next.startsWith('((',start),'Expected ((original success expression) || (new recognizer with original arguments))');
    const last=next.lastIndexOf('||',end-1);requireEdit(last>start,'Missing rule disjunction');
    const split=next.lastIndexOf(')',last);requireEdit(split>start,'Missing original rule parentheses');
    const call=tail.exec(next.slice(split,end));requireEdit(call,'Expected only a fresh recognizer applied to the original arguments');
    calls.push(call[1]!);start+=2;end=split;
  }
  requireEdit(next.slice(start,end)===previous,'Original success expression changed');return calls;
}
async function production(p:Paths,s:Site,reference:Src,old:Src,next:Src,historical:boolean,signal?:AbortSignal) {
  const pd=decl(reference,s.pred),pr=decl(reference,s.proof),{prefix,success,suffixText}=parts(s,pd);
  const original=new Set(words(masked(old.text))),added=new Set<string>(),computes=new Set<string>();
  const allowed=new Set([...words(masked(reference.text)),...`if then else match with when not true false assert assert_norm requires ensures Lemma Tot private let in rec ().`.split(' ')]);
  const operations=new Set([...pure,...structural[s.mod]!.split(' ')]);
  const dependencies=new Map<string,string[]>(),inProof=new Set<string>();
  const probes:string[]=[],used:string[]=[],locals=new Set<string>();let i=0,a=0,b=0,gaps:string[]=[],changedProof=false;
  for(const span of next.spans){
    const gap=next.text.slice(b,span.start),d=next.text.slice(span.start,span.end);b=span.end;
    const prev=old.spans[i],prior=prev && old.text.slice(prev.start,prev.end),nm=nameOf(d);
    if(nm && d!==prior && !original.has(nm)){
      requireEdit(!added.has(nm) && /^private\s+let\b/.test(d),'Expected a fresh private helper');
      requireEdit(freshName.test(nm),'Helper must use the fresh rule namespace, never an operator or imported name');
      const exec=helperHeader.exec(masked(d));
      if(exec){
        const params=new Set<string>();for(const m of exec[3]!.matchAll(new RegExp(binder,'g')))for(const arg of m[1]!.split(/\s+/)){
          requireEdit(!params.has(arg) && !added.has(arg) && !operations.has(arg) && !arg.startsWith('rule_local_') && arg!==nm,'Duplicate or shadowing helper parameter');params.add(arg);
        }
        requireEdit(!exec[1] || params.has(exec[7]??''),'Recursive helper needs an explicit decreasing parameter');
        const body=d.slice(exec[0].length);const available=new Set(computes);if(exec[1])available.add(nm);
        executable(body,params,available,operations);computes.add(nm);probes.push(probeTerm(body));
      }else{
        const n=lemmaBody(d);proofTerm(d.slice(0,n),new Set([...allowed,nm]));proofTerm(d.slice(n),allowed);probes.push(probeTerm(d.slice(n)));
      }
      const ws=words(masked(d));dependencies.set(nm,ws.filter(w=>added.has(w)));for(const w of ws)if(w.startsWith('rule_local_'))locals.add(w.split('.')[0]!);
      added.add(nm);allowed.add(nm);probes.push(d);gaps.push(gap);continue;
    }
    requireEdit(prev && prior!==undefined,'Added, removed or reordered declaration');
    checkGap(old.text.slice(a,prev.start),gaps,gap);gaps=[];a=prev.end;i++;
    if(prior===d){if(nm)allowed.add(nm);continue;}
    if(nm===s.pred && nameOf(prior)===nm){
      requireEdit(prior.startsWith(prefix) && d.startsWith(prefix) && prior.endsWith(suffixText) && d.endsWith(suffixText) &&
        d.length>=prefix.length+suffixText.length,'Predicate signature, protected guard or suffix changed');
      const calls=extension(s,middle(d,prefix,suffixText),historical?success:middle(prior,prefix,suffixText));
      requireEdit(calls.length>0 && (historical || calls.length===1) && calls.every(c=>computes.has(c)),'Rule must extend one success expression with a new private recognizer');used.push(...calls);
      probes.push(probeTerm(d.slice(parts(s,pd).header.length)));
    }else if(nm===s.proof && nameOf(prior)===nm){
      const n=lemmaBody(pr),k=lemmaBody(d);requireEdit(pr.slice(0,n)===d.slice(0,k),'Linked semantic proof contract changed');
      const body=d.slice(k);proofTerm(body,allowed);probes.push(probeTerm(body));changedProof=norm(masked(body))!==norm(masked(prior.slice(k)));
      for(const w of words(masked(body))){if(added.has(w))inProof.add(w);if(w.startsWith('rule_local_') && !original.has(w))locals.add(w.split('.')[0]!);}
    }else requireEdit(false,'Edited declaration outside selected rule and linked proof');
  }
  requireEdit(i===old.spans.length,'Missing original rule declaration');checkGap(old.text.slice(a),gaps,next.text.slice(b));
  requireEdit(used.length && changedProof,'Require an actual selected predicate extension and linked proof change');
  if(!historical){
    const needed=new Set([...used,...inProof]);for(const n of needed)for(const d of dependencies.get(n)??[])needed.add(d);
    requireEdit([...added].every(n=>needed.has(n)),'Unrelated private helper outside the selected rule/proof');
  }
  await probe(p,path(s.mod),probes,signal);return [...added,...locals];
}

async function controls(p:Paths,src:Src,before:string,s:Site,signal?:AbortSignal) {
  requireEdit(src.text.startsWith(before),'Registered tests are append-only');
  const names:string[]=[],probes:string[]=[],outcomes=new Set<boolean>();let pos=before.length;
  const concrete=new Set([...src.spans.filter(d=>d.end<=before.length).map(d=>nameOf(before.slice(d.def,d.end))).filter((w):w is string=>!!w),'true_expr','false_expr','bool_sort','true','false','Some','None','App','Var','mk_eq_expr','mk_not_expr']);
  for(const d of src.spans){if(d.end<=pos)continue;
    requireEdit(d.start>=pos && !masked(src.text.slice(pos,d.start)).trim(),'Control must be a new checked declaration');pos=d.end;
    const text=src.text.slice(d.start,d.end),header=/^(?:private\s+)?let\s+([a-z][\w]*)\s*\(\s*\)\s*:\s*Lemma\s+/.exec(text),n=lemmaBody(text);
    requireEdit(header && freshName.test(header[1]!), 'Expected a fresh closed positive/negative rule control');names.push(header[1]!);
    const prop=text.slice(header[0].length,n-1).trim(),rhs=text.slice(n).trim();requireEdit(/^assert_norm\s*\(/.test(rhs) && norm(rhs.replace(/^assert_norm\s*/,''))===norm(prop),'Test must normalize its exact proposition');
    probes.push(text,probeTerm(rhs));
    requireEdit(prop.startsWith('(') && prop.endsWith(')'),'Parenthesize the tested proposition');let call=prop.slice(1,-1).trim();
    const neg=/^not\s*\(([\s\S]*)\)$/.exec(call);if(neg)call=neg[1]!.trim();
    const head=`${s.mod}.${s.pred}`;requireEdit(call.startsWith(head) && /^\s/.test(call.slice(head.length)),'Control must call the selected fully qualified predicate');
    // Closed first-order applications, numerals and lists only. No `|| true`, shadowing,
    // sequenced effects, wildcards, match branches, fabricated calls, or symbolic parameters.
    const args=call.slice(head.length),tokens=args.match(/[a-zA-Z_][\w']*|-?[0-9]+|[()[\];]|\S/g)??[];let at=0;
    function atom():void {
      const t=tokens[at++];requireEdit(t,'Missing concrete control argument');
      if(t==='('){requireEdit(concrete.has(tokens[at++]??''),'Expected immutable concrete constructor/helper');while(tokens[at]!==')')atom();at++;}
      else if(t==='['){if(tokens[at]!==']'){atom();while(tokens[at]===';'){at++;atom();}}requireEdit(tokens[at++]===']','Invalid concrete list argument');}
      else requireEdit(/^-?\d+$/.test(t) || concrete.has(t),'Expected immutable concrete test argument, not '+t);
    }
    for(const _ of s.args.split(' '))atom();requireEdit(at===tokens.length,'Control has extra arguments or a different success predicate');outcomes.add(!neg);
  }
  requireEdit(names.length>=2 && outcomes.size===2 && !masked(src.text.slice(pos)).trim(),'Require both matching and nonmatching concrete controls');
  await probe(p,path(s.test),probes,signal);return names;
}

const manifest='fstar/tools/checker_modules.json';
async function registry(p:Paths,reference:string,parent:string,signal?:AbortSignal,selected?:string) {
  oid(reference);oid(parent);const memo=new Map<string,Promise<Src>>();
  check(isAbsolute(p.fstarExe) && (await must(['/usr/bin/sha256sum','--',p.fstarExe],{cwd:p.repo,signal})).startsWith('360741f618a1882b3bb6273afc98e7d564b76448c7a96b00d60c71c0d3abb46a '),'Wrong pinned F* parser');
  function source(rev:string,file:string){const key=rev+file;if(!memo.has(key))memo.set(key,(async()=>{const text=await blob(p,rev,file,signal);const [spans]=await segments(p,file,[text],signal);return {text,spans:spans!};})());return memo.get(key)!;}
  const siteList=reference===RULE_REFERENCE?sites:sortedSites,siteOf=new Map<string,Site>();
  const changes=(await git(p,signal,'diff','--no-renames','--raw','-z','--no-abbrev',reference,parent,'--','fstar')).split('\0');
  const touched=new Set<string>(),invalid=new Set<string>();
  for(let i=0;i+1<changes.length;i+=2){const file=changes[i+1]!;touched.add(file);if(!/^:100644 100644 [a-f0-9]{40} [a-f0-9]{40} M$/.test(changes[i]!))invalid.add(file);}
  const hooks:RuleHook[]=[];
  if([...touched].some(f=>f.startsWith('fstar/tools/') || /\.(?:ml|mli|fsti)$/.test(f) || (invalid.has(f) && /^fstar\/[^/]+\.fst$/.test(f))))return {hooks,source,siteOf};
  const registered=JSON.parse(await blob(p,reference,manifest,signal)) as {modules:string[];tests:string[]};
  // Changes in any production dependency must preserve its reviewed contract. Check prior
  // extensions by the same structural policy, not by accepting a same-named replacement.
  const changed=[...touched].filter(f=>/^fstar\/[^/]+$/.test(f) && (registered.modules.includes(basename(f)) || siteList.some(s=>path(s.test)===f)));
  const invalidProduction=new Set<string>(),proofOnly=new Set<string>();
  for(const f of changed){
    const ref=await source(reference,f),test=registered.tests.includes(basename(f)),s=siteList.find(x=>path(x.mod)===f);
    try {
      const now=await source(parent,f);
      try{
        // Build repairs may change a dependency's or a caller's proof body, never its
        // original header or executable declarations. Receipts confer no exception.
        const names=await checkProofBodies(p,f,ref.text,now.text,signal,test);
        await checkParentHelperNames(p.repo,reference,names,signal);proofOnly.add(f);
      }catch(e){
        if(!(e instanceof CandidateRejection) || !s)throw e;
        const names=await production(p,s,ref,ref,now,true,signal);await checkParentHelperNames(p.repo,reference,names,signal);
      }
    }catch(e){if(!(e instanceof CandidateRejection || e instanceof SiteMismatch))throw e;invalidProduction.add(f);}
  }
  const depends=new Map<string,Set<string>>();
  async function affected(file:string,seen:Set<string>):Promise<boolean>{
    if(invalidProduction.has(file))return true;if(!invalidProduction.size || seen.has(file))return false;seen.add(file);
    if(!depends.has(file)){const ref=await blob(p,reference,file,signal);depends.set(file,new Set(words(masked(ref)).map(w=>path(w.split('.')[0]!)).filter(f=>f!==file && registered.modules.includes(basename(f)))));}
    for(const dep of depends.get(file)!)if(await affected(dep,seen))return true;return false;
  }
  for(const s of siteList){const hook=`${s.mod}.${s.pred}`,file=path(s.mod),test=path(s.test);if(selected && selected!==hook)continue;
    if(!registered.modules.includes(basename(file)) || !registered.tests.includes(basename(test)) || invalid.has(test) || invalidProduction.has(test) || invalidProduction.has(path('Z3NativeProof')))continue;
    const seen=new Set<string>();let stale=false;for(const mod of new Set([s.mod,...s.callers.map(c=>c.split('.')[0]!)]))if(await affected(path(mod),seen))stale=true;
    if(stale)continue;
    try {
      const ref=await source(reference,file),live=touched.has(file)?await source(parent,file):ref;
      const p0=decl(ref,s.pred),l0=decl(ref,s.proof),p1=decl(live,s.pred),l1=decl(live,s.proof),{prefix,header,suffixText}=parts(s,p0);
      const callers=[];for(const name of s.callers){const [mod,member]=name.split('.') as [string,string],f=path(mod);check(registered.modules.includes(basename(f)),'Unregistered native caller');
        const d=decl(await source(reference,f),member),current=touched.has(f)?decl(await source(parent,f),member):d,lemma=member.startsWith('lemma_');
        if(d!==current && !(proofOnly.has(f) && lemma && current.slice(0,lemmaBody(current))===d.slice(0,lemmaBody(d)))){stale=true;break;}
        const end=lemma?lemmaBody(d):d.indexOf(' =');check(end>0,'Missing reviewed caller signature');callers.push({name,sha256:digest(current),referenceSha256:digest(d),signature:d.slice(0,end).trimEnd()});}
      if(stale)continue;
      const signature=header,contract=l1.slice(0,lemmaBody(l1));
      check(p1.startsWith(prefix) && p1.endsWith(suffixText) && contract===l0.slice(0,lemmaBody(l0)),'Changed reviewed rule contract');
      const operations=[...pure,...structural[s.mod]!.split(' ')];
      const policySha256=digest(JSON.stringify([reference,policy,s,operations,digest(p0),digest(l0),callers]));
      hooks.push({hook,module:file,tests:[test],signature,lemma:`${s.mod}.${s.proof}`,contract,guard:s.guard,success:middle(p1,prefix,suffixText),operations,callers,reference,policySha256,editForm:policy.replace('ARGS',s.args)});
      siteOf.set(hook,s);
    } catch(e) { if(!(e instanceof SiteMismatch))throw e; }
  }
  return {hooks,source,siteOf};
}
const referenceOf=(p:Paths)=>isPrivateCampaign(p)?oid(p.reviewedUpstream!):RULE_REFERENCE;
/** Hooks authenticated against an explicit reference commit. */
export async function reviewedHooksAt(p:Paths,reference:string,parent:string,signal?:AbortSignal):Promise<RuleHook[]> {return (await registry(p,reference,parent,signal)).hooks;}
export async function reviewedHooks(p:Paths,parent:string,signal?:AbortSignal):Promise<RuleHook[]> {return reviewedHooksAt(p,referenceOf(p),parent,signal);}
export async function checkRuleEdit(p:Paths,parent:string,hookId:string,changes:readonly RuleChange[],signal?:AbortSignal,reference=referenceOf(p)):Promise<void>{
  const {hooks,source,siteOf}=await registry(p,reference,parent,signal,hookId),h=hooks.find(h=>h.hook===hookId);requireEdit(h,'No authenticated rule hook at captured parent');
  const s=siteOf.get(hookId)!;const seen=new Set<string>(),names:string[]=[];
  for(const c of changes){requireEdit(!seen.has(c.file) && (c.file===h.module || h.tests.includes(c.file)) && c.before!==c.after,'Non-rule file, duplicate or empty edit');seen.add(c.file);
    const old=await source(parent,c.file);check(old.text===c.before,'Candidate before-bytes differ from immutable parent');
    const code=masked(c.after);requireEdit(!/^\s*#(?:line|lang)\b|```/m.test(code),'Unsupported rule source remapping or extension');
    const directives=(src:string)=>src.split('\n').filter(l=>/^\s*#(?:[a-z]+-options|lang|line|light|restart-solver|load|use)\b/.test(l)).join('\n');
    requireEdit(directives(c.after)===directives(c.before),'Rule edit adds or changes a compiler directive');
    const [spans]=await segments(p,c.file,[c.after],signal),next={text:c.after,spans:spans!};
    if(c.file===h.module)names.push(...await production(p,s,await source(reference,c.file),old,next,false,signal));
    else names.push(...await controls(p,next,c.before,s,signal));
  }
  requireEdit(seen.has(h.module) && h.tests.some(t=>seen.has(t)),'Require rule implementation, linked proof and positive/negative checked controls');
  requireEdit(new Set(names).size===names.length,'Duplicate helper/control name');await checkParentHelperNames(p.repo,parent,names,signal);
}
