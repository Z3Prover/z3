import { mkdir, realpath } from 'node:fs/promises';
import { dirname, join } from 'node:path';
import { type Parent, atomicJson, check, digest } from './publication.ts';
import { recoveryLemma } from './recovery-verify.ts';

export type Recovery = Parent & {pr:number|null;evaluator:string;out:string;dir:string;file:string;line:number;name:string;source:string;diagnostic:string;cache?:string;priorDiagnostic?:string};

/** Parse only a strict compiler obligation in a named, implemented lemma. Infrastructure errors are not proofs. */
export function proofDiagnostic(log:string, sourceFor:(module:string)=>string) {
  const plain=log.replace(/\x1b\[[0-9;]*[A-Za-z]/g,'');
  const fatal=[...plain.matchAll(/^\s*\|?\s*F\*(?: verification|\/Pulse regressions) failed: (Z3[A-Za-z0-9_]+\.fst)\s*$/gm)];
  const errors=[...plain.matchAll(/^\* Error (\d+) at (Z3[A-Za-z0-9_]+\.fst)\((\d+),\d+-\d+,\d+\):\s*$/gm)];
  check(fatal.length===1 && errors.length===1 && (plain.match(/^\* (?:Error|Fatal)\b/gm)??[]).length===1 &&
    fatal[0]![1]===errors[0]![2] && fatal[0]!.index!>errors[0]!.index!,'Not one strict F* proof failure in a registered checker module');
  const m=errors[0]!,module=m[2]!,source=sourceFor(module),line=Number(m[3]),lines=source.split('\n');
  check(line>0 && line<=lines.length,'Compiler error range outside source');
  const error=plain.slice(m.index!+m[0].length,fatal[0]!.index),goal=/^\s*- Failed to prove:\s*([^\r\n]{1,512})\s*$/m.exec(error)?.[1];
  check(goal && /^[\x20-\x7e]+$/.test(goal) && !/https?:|\/home\/|\/btrfs\//.test(goal),'Compiler did not identify a printable proof obligation');
  let i=line-1;for(;i>=0 && !/^(?:let(?:\s+rec)?|and)\s+([A-Za-z_][\w']*)\b/.test(lines[i]!);i--){/* walk to the enclosing implementation */}
  const decl=/^(?:let(?:\s+rec)?|and)\s+([A-Za-z_][\w']*)\b/.exec(lines[i]??'');
  check(decl && /:\s*(?:FStar\.Pervasives\.)?Lemma\b/.test(lines.slice(i,line).join('\n')),'Failed obligation is not in a named Lemma implementation');
  const name=module.slice(0,-4)+'.'+decl[1];
  check(error.split('\n').some(s=>s.startsWith(name+', profiled FStarC.TypeChecker.Tc.process_one_decl:')),'Compiler declaration name does not match failed source range');
  const diagnostic=`F* Error ${m[1]} at ${module}:${line}; failed to prove: ${goal.trim()}${error.includes('The SMT query timed out')?' (SMT query timed out)':''}`;
  const file='fstar/'+module;
  return {file,line,name,source:recoveryLemma(source,file,name,line),diagnostic};
}

export async function beginRecovery(r:Recovery){
  await mkdir(dirname(r.dir),{recursive:true,mode:0o700});check(await realpath(dirname(r.dir))===dirname(r.dir),'Aliased recovery workspace');
  await mkdir(r.dir,{mode:0o700});const {source,...binding}=r;await atomicJson(join(r.dir,'request.json'),{...binding,sourceSha256:digest(source)});
}
