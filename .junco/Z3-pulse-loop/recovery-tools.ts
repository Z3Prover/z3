import { closeSync, constants, copyFileSync, fstatSync, ftruncateSync, lstatSync, mkdirSync, openSync, readdirSync, readFileSync, realpathSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import type { AgentTool } from '@earendil-works/pi-agent-core';
import { createEditTool, createReadTool } from '@earendil-works/pi-coding-agent';
import type { TSchema } from 'typebox';
import { Value } from 'typebox/value';
import { must } from './evaluation.ts';
import { check, oid } from './publication.ts';
import type { Recovery } from './recovery.ts';

const writable = /^fstar\/Z3[A-Za-z0-9_]+\.fst$/;
const readable = /^fstar\/(?:Z3[A-Za-z0-9_]+\.fsti?|README\.md|PROOF_CHECKING\.md|tools\/checker_modules\.json)$/;
const maxBytes = 4 * 1024 * 1024;
export type RecoveryWorkspace = { root: string; files: ReadonlySet<string>; editable: ReadonlySet<string>; active: () => boolean; readParent?: (path:string) => Promise<Buffer> };

/** Only regular files in the immutable parent are capabilities, never entries supplied by the model. */
export async function proofWorkspace(root:string, parent:string, allowed:readonly string[]|null, active:() => boolean, signal:AbortSignal):Promise<RecoveryWorkspace> {
  oid(parent);
  const identity=lstatSync(root);
  check(identity.isDirectory() && identity.uid===process.getuid!() && realpathSync(root)===root,'Aliased proof workspace');
  const git = (...args:string[]) => must(['/usr/bin/git', '--no-optional-locks', ...args], {cwd:root, signal});
  const [tree, json] = await Promise.all([git('ls-tree','-rz',parent,'--','fstar'), git('cat-file','blob',`${parent}:fstar/tools/checker_modules.json`)]);
  const {modules, tests} = JSON.parse(json);
  check(Array.isArray(modules) && Array.isArray(tests), 'Missing checker source and test scope');
  const files = new Set(tree.split('\0').flatMap(entry => {
    const path = /^100644 blob [0-9a-f]{40}\t(.+)$/.exec(entry)?.[1];
    return path && readable.test(path) ? [path] : [];
  }));
  const registered = [...files].filter(path => writable.test(path) && (modules.includes(path.slice(6)) || tests.includes(path.slice(6))));
  check(allowed===null || allowed.every(path=>registered.includes(path)), 'Unregistered editable proof file');
  if(allowed!==null)for(const path of files)if(/\.fsti?$/.test(path) && !registered.includes(path.replace(/\.fsti$/,'.fst')))files.delete(path);
  const editable = new Set(allowed ?? registered);
  // The generator reads Git objects, not a publisher worktree that may be changed or switched.
  const readParent = allowed?.length===0 ? async (path:string) => {
    check(files.has(path),'Not a tracked immutable proof input');
    const bytes=Buffer.from(await git('cat-file','blob',`${parent}:${path}`));
    check(bytes.length<=maxBytes,'Immutable proof exceeds file size limit');return bytes;
  } : undefined;
  return {root,files,editable,readParent,active:()=>{
    if(signal.aborted || !active())return false;
    const now=lstatSync(root,{throwIfNoEntry:false});
    return now?.dev===identity.dev && now.ino===identity.ino && realpathSync(root)===root;
  }};
}

export async function recoveryWorkspace(r: Recovery, active: () => boolean, signal: AbortSignal): Promise<RecoveryWorkspace> {
  const w=await proofWorkspace(join(r.dir,'candidate'),r.P,null,active,signal);
  check(w.files.has(r.file), 'Diagnosed proof is not a regular tracked recovery source');
  return w;
}

/** A private directory of copied proof sources: checker modules, library modules and, for the Supervisor, workflow sources. */
export function snapshotWorkspace(o:{root:string;fstar:string|null;library:string;workflow?:string;create?:string;seed?:string;active:()=>boolean}):RecoveryWorkspace {
  mkdirSync(join(o.root,'fstar','theories'),{recursive:true,mode:0o700});
  const files=new Set<string>(), editable=new Set<string>();
  const copy=(dir:string,keep:(name:string)=>boolean,to:string)=>{
    for(const name of readdirSync(dir))if(keep(name) && lstatSync(join(dir,name)).isFile()){
      copyFileSync(join(dir,name),join(o.root,to,name),constants.COPYFILE_FICLONE);files.add(`${to}/${name}`);
    }
  };
  if(o.fstar)copy(o.fstar,n=>/^Z3[A-Za-z0-9_]+\.fsti?$/.test(n) || n==='README.md' || n==='PROOF_CHECKING.md','fstar');
  copy(o.library,n=>/^Z3Law[A-Za-z0-9]+\.fst$/.test(n),'fstar/theories');
  if(o.workflow){mkdirSync(join(o.root,'workflow'),{mode:0o700});copy(o.workflow,n=>/^[A-Za-z0-9_.-]+\.(?:ts|py|yml|md)$/.test(n),'workflow');}
  if(o.create){
    const path=`fstar/theories/${o.create}.fst`;
    writeFileSync(join(o.root,path),o.seed??`module ${o.create}\n`,{flag:'wx',mode:0o600});files.add(path);editable.add(path);
  }
  const identity=lstatSync(o.root);
  check(identity.isDirectory() && realpathSync(o.root)===o.root,'Aliased snapshot workspace');
  return {root:o.root,files,editable,active:()=>{
    if(!o.active())return false;
    const now=lstatSync(o.root,{throwIfNoEntry:false});
    return now?.dev===identity.dev && now.ino===identity.ino && realpathSync(o.root)===o.root;
  }};
}

/** The Pi tools keep their normal schemas, matching and output, but never receive an unchecked path. */
export function recoveryTools(workspace: () => RecoveryWorkspace | undefined, readOnly=false): AgentTool[] {
  return (readOnly ? [createReadTool('.')] : [createReadTool('.'), createEditTool('.')]).map((template): AgentTool => ({
    ...template, name: `${template.name}_proof`, replay:'never',
    execute: async (id, args, signal) => {
      const w = workspace(), editing = template.name === 'edit';
      const live = () => {
        signal?.throwIfAborted();
        check(w && workspace() === w && w.active(), 'No active proof editing turn');
      };
      live();
      check(typeof args === 'object' && args !== null && 'path' in args && typeof args.path === 'string', 'Expected a repository-relative proof file path');
      const path = args.path;
      check(w && (editing ? w.editable : w.files).has(path), 'Path outside permitted recovery files');
      const target = join(w.root,path);
      const access = async (absolute: string) => { live(); check(absolute === target, 'Recovery path changed'); };
      // Check the opened descriptor, not just the pathname: reject symlinks, hard links and special files.
      const file = <T>(absolute: string, write: boolean, use: (fd:number) => T): T => {
        live(); check(absolute === target && (!write || editing), 'Recovery file access denied');
        let fd: number | undefined;
        try {
          fd = openSync(target, (write ? constants.O_RDWR : constants.O_RDONLY) | constants.O_NOFOLLOW | constants.O_NONBLOCK);
          const stat = fstatSync(fd);
          check(stat.isFile() && stat.uid===process.getuid!() && stat.nlink === 1 && stat.size <= maxBytes && realpathSync(`/proc/self/fd/${fd}`) === target, 'Invalid proof file');
          return use(fd);
        } catch { throw new Error('Cannot access the regular tracked recovery file'); }
        finally { if (fd !== undefined) closeSync(fd); }
      };
      const operations = {
        access, readFile: async (p:string) => {
          if(!w.readParent)return file(p,false,fd=>readFileSync(fd));
          await access(p);const bytes=await w.readParent(path);live();return bytes;
        },
        writeFile: async (p:string,content:string) => {
          check(Buffer.byteLength(content) <= maxBytes, 'Edited proof exceeds file size limit');
          file(p,true,fd=>{ ftruncateSync(fd,0); writeFileSync(fd,content); });
        },
      };
      const execute = <T extends TSchema>(tool: AgentTool<T>) => {
        check(Value.Check(tool.parameters,args), 'Invalid recovery file tool arguments');
        return tool.execute(id,args,signal);
      };
      return editing ? execute(createEditTool(w.root,{operations})) : execute(createReadTool(w.root,{operations}));
    },
  }));
}
