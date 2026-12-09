"""Private native Z3 terms, never Pulse checker verdicts. Invoked after verify-selection."""
import collections
import ctypes
import hashlib
import json
import mmap
import os
from pathlib import Path
import re
import resource
import secrets
import signal
import stat
import struct
import subprocess
import sys
import tempfile
import time

MIB = 1024 * 1024
INPUT, TERM, OUTPUT, RETAIN = 64*MIB, 16*MIB, 64*MIB, 128*MIB
CASE_TIME, CHECK_MS = 60, 10_000
COHORTS = {'qfff': (25,600), 'smtlib-sample': (225,3600), 'smtlib-extended': (285,3600),
           'qfbv': (300,1800), 'fstar-build': (583,1800), 'proofs': (17,1800)}
LEX = re.compile(rb';[^\n]*|"(?:[^"\x5c]++|"")*"|\|[^|\x5c]*\||#\||[()"|\x5c]')
HEAD = re.compile(rb'\([ \r\n\t]*([a-z][a-z0-9-]*)(?=[\s;)])')
SAFE = set(b'assert declare-fun declare-const declare-sort define-sort define-fun define-fun-rec define-funs-rec declare-datatype declare-datatypes set-logic set-info push pop echo get-info get-proof exit check-sat check-sat-assuming set-option'.split())
OPTIONS = set(b'global-decls smt.mbqi auto_config produce-unsat-cores model smt.case_split smt.relevancy rewriter.enable_der rewriter.sort_disjunctions pi.decompose_patterns smt.arith.solver smt.arith.nl rlimit produce-models produce-proofs'.split())


class CaseIssue(Exception):
    """One measured input was not certifiable; not an authority/host failure."""


def require(value, message):
    if not value:
        raise RuntimeError(message)


def commands(data):
    # Frame commands only. Z3 itself parses every assertion, scope and assumption.
    if b'\0' in data:
        raise CaseIssue('NUL in input')
    queries, depth, end, stop = [], 0, 0, None
    for token in LEX.finditer(data):
        at = token.start()
        c = data[at]
        if depth == 0 and data[end:at].strip():
            raise CaseIssue('unframed input')
        if c == 40:
            if depth == 0:
                if stop is not None:
                    raise CaseIssue('command after exit')
                start = at
            depth += 1
        elif c == 41:
            if depth <= 0:
                raise CaseIssue('unexpected close')
            depth -= 1
            if depth == 0:
                head = HEAD.match(data,start,at+1)
                name = head[1] if head else None
                if name not in SAFE:
                    raise CaseIssue('unsupported input command: ' + repr(name))
                if name == b'set-option':
                    option = re.fullmatch(rb'\(\s*set-option\s+:([a-z._-]+)\s+(true|false|[0-9]{1,10})\s*\)',data[start:at+1])
                    if not option or option[1] not in OPTIONS or option.groups() == (b'produce-proofs',b'false'):
                        raise CaseIssue('unsupported input option')
                if name in (b'check-sat',b'check-sat-assuming'):
                    queries.append((start,at+1))
                    if len(queries)>65536:
                        raise CaseIssue('query count limit')
                if name == b'exit':
                    stop = start
            end = at+1
        elif c == 59:
            if depth == 0:
                end = token.end()
        elif depth == 0 or c not in (34,124) or token.end()-at < 2:
            raise CaseIssue('unsupported or ambiguous SMT-LIB quoting')
    if depth or data[end:].strip() or not queries:
        raise CaseIssue('incomplete input or no queries')
    return queries, stop if stop is not None else len(data)


def sandbox(exe):
    # In addition to the allowlist, deny file writes, input includes, child program execution
    # and access to the private worktrees. Only the ELF loader and system libraries are readable.
    require(os.uname().machine == 'x86_64', 'certificate confinement requires Linux x86_64')
    libc = ctypes.CDLL(None,use_errno=True)
    def checked(n):
        if n < 0:
            err = ctypes.get_errno()
            raise OSError(err,os.strerror(err))
        return n
    abi = checked(libc.syscall(444,None,0,1))
    require(abi >= 3, 'Landlock truncate confinement unavailable')
    access = (1 << (16 if abi >= 5 else 15)) - 1
    rules = checked(libc.syscall(444,struct.pack('=Q',access),8,0))
    for path,rights in [(exe,5),('/usr/lib',4),('/etc/ld.so.cache',4),('/lib64/ld-linux-x86-64.so.2',5)]:
        fd=os.open(path,os.O_PATH)
        try:
            checked(libc.syscall(445,rules,1,struct.pack('=Qi',rights,fd),0))
        finally:
            os.close(fd)
    def restrict():
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        resource.setrlimit(resource.RLIMIT_AS,(2*1024*MIB,)*2)
        resource.setrlimit(resource.RLIMIT_FSIZE,(OUTPUT,OUTPUT))
        resource.setrlimit(resource.RLIMIT_CPU,(CASE_TIME+1,CASE_TIME+1))
        checked(libc.prctl(38,1,0,0,0))  # PR_SET_NO_NEW_PRIVS
        checked(libc.syscall(446,rules,0))
    return rules,restrict


def stamp(path):
    s=path.stat()
    return (s.st_dev,s.st_ino,s.st_size,s.st_ctime_ns,s.st_mtime_ns)


def hashfile(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def instrument(f,data,queries,stop,key,reference,strict):
    def mark(i,part):
        f.write(b'\n(echo "'+key+b':'+str(i).encode()+b':'+part+b'")\n')
    pos=0
    for i,(start,end) in enumerate(queries,1):
        f.write(memoryview(data)[pos:start]); mark(i,b'check'); f.write(memoryview(data)[start:end]); mark(i,b'result')
        if reference is not None and reference[i-1]=='unsat':
            f.write(b'(get-proof)\n'); mark(i,b'proof')
            if strict:
                f.write(b'(ff-check-native-proof)\n'); mark(i,b'replay')
        pos=end
    f.write(memoryview(data)[pos:stop]); mark(0,b'done'); f.write(memoryview(data)[stop:]); f.write(b'\n'); f.seek(0)


def capture(exe,restrict,script,out,proofs,deadline):
    left=deadline-time.monotonic()
    if left<=0:
        raise CaseIssue('timeout')
    seed=0 if proofs else 1
    args=[str(exe),'-in','-smt2',f'-t:{CHECK_MS}',f'smt.random_seed={seed}',f'sat.random_seed={seed}','proof='+str(proofs).lower()]
    with tempfile.TemporaryFile() as err:
        try:
            result=subprocess.run(args,stdin=script,stdout=out,stderr=err,preexec_fn=restrict,timeout=left,env={})
        except subprocess.TimeoutExpired as e:
            raise CaseIssue('timeout') from e
        if result.returncode == -signal.SIGXFSZ or max(err.tell(),out.tell())>=OUTPUT:
            raise CaseIssue('solver output limit')
        if result.returncode or not out.tell():
            out.seek(0); err.seek(0)
            # Never include unbounded or model-selected output in a receipt.
            snippet=(err.read(512) or out.read(512)).decode('utf-8','replace')
            raise CaseIssue(f'solver exit {result.returncode}: {snippet}')
        if err.tell():
            err.seek(0)
            with mmap.mmap(err.fileno(),0,access=mmap.ACCESS_READ) as msgs:
                if re.search(rb'(?im)^(?:\(error|error[: ]|unsupported\b)',msgs):
                    raise CaseIssue('solver reported a diagnostic error')


def full_term(buf,lo,hi):
    if buf[lo:lo+2]!=b'((':
        return False
    depth=roots=children=0
    last=-1; proof=False
    for token in LEX.finditer(buf,lo,hi):
        i=token.start(); c=buf[i]
        if c==40:
            if depth==0:
                roots+=1
            elif depth==1:
                if proof:
                    return False
                proof=bool(re.compile(rb'\(proof\s+\(').match(buf,i,hi))
            elif depth==2 and proof:
                children+=1
            depth+=1
        elif c==41:
            depth-=1
            if depth<0:
                return False
            last=token.end()
        elif c!=59 and (c not in (34,124) or token.end()-i<2):
            return False
    return depth==0 and roots==children==1 and proof and not buf[last:hi].strip()


def transcript(buf,key,n,reference,strict):
    # Only the injected, unpredictable, exact-line markers delineate query outputs.
    matches=iter(re.finditer(rb'(?m)^'+key+rb':([0-9]+):([a-z]+)\r?\n',buf))
    pos=0
    def until(i,part):
        nonlocal pos
        m=next(matches,None)
        if not m or m[1]!=str(i).encode() or m[2]!=part:
            raise CaseIssue('incomplete or misordered query transcript')
        begin=pos; pos=m.end(); return begin,m.start()
    verdicts,objects=[],[]
    for i in range(1,n+1):
        until(i,b'check'); lo,hi=until(i,b'result')
        if hi-lo>16 or (raw:=buf[lo:hi].strip()) not in (b'sat',b'unsat',b'unknown'):
            raise CaseIssue('malformed check-sat response')
        verdicts.append(raw.decode())
        if reference is not None and reference[i-1]=='unsat':
            lo,hi=until(i,b'proof')
            # get-proof (non-pretty printer) emits one wrapped (proof <term>), possibly
            # preceded inside its wrapper by declarations. Never accept just UNSAT text.
            if raw!=b'unsat' or not full_term(buf,lo,hi):
                raise CaseIssue('missing native proof term or verdict mismatch')
            if strict:
                a,b=until(i,b'replay')
                if b-a>100 or not re.fullmatch(rb'\(ff-native-proof-checked :field-lemmas [0-9]+\)\s*',buf[a:b]):
                    raise CaseIssue('native finite-field proof replay failed')
            objects.append((i,lo,hi))
    until(0,b'done')
    if next(matches,None) or buf[pos:].strip() or re.search(rb'(?m)^\(error(?:\s|\))|^unsupported\s*$',buf):
        raise CaseIssue('unexpected solver output')
    return verdicts,objects


def retain(buf,lo,hi,rounddir,ordinal,objects):
    if hi-lo>TERM:
        return {'status':'proof-size-limit','bytes':hi-lo}
    with memoryview(buf)[lo:hi] as data:
        digest=hashlib.sha256(data).hexdigest()
        if digest not in objects:
            if sum(objects.values())+len(data)>RETAIN:
                return {'status':'round-storage-limit','bytes':len(data),'sha256':digest}
            dest=rounddir/'objects'/digest
            for i in range(max(0,ordinal-len(COHORTS)),ordinal):
                prev=rounddir.parent.parent/str(i)/'work'/'objects'/digest
                if not prev.exists():
                    continue
                require(prev.resolve(strict=True)==prev and prev.is_file() and prev.stat().st_size==len(data) and hashfile(prev)==digest,'changed retained certificate object')
                os.link(prev,dest); break
            else:
                with dest.open('xb') as f:
                    f.write(data); f.flush(); os.fsync(f.fileno())
                dest.chmod(0o400)
            objects[digest]=len(data)
        return {'status':'proved','bytes':len(data),'sha256':digest,'artifact':'objects/'+digest}


def measure(exe,restrict,rounddir,ordinal,objects,data,strict,deadline,row):
    spans,stop=commands(data); row['expectedQueries']=len(spans)
    if row['interactive'] is False and len(spans)!=1:
        raise CaseIssue('batch file has multiple queries')
    ref=None
    for proof in (False,True):
        key=secrets.token_hex(24).encode()
        with tempfile.TemporaryFile() as script,tempfile.TemporaryFile() as out:
            instrument(script,data,spans,stop,key,ref,strict)
            capture(exe,restrict,script,out,proof,deadline)
            with mmap.mmap(out.fileno(),0,access=mmap.ACCESS_READ) as buf:
                results,terms=transcript(buf,key,len(spans),ref,strict)
                if not proof:
                    ref=results
                    row['queries']=[{'checkIndex':i,'referenceVerdict':v,'status':'not-certified'} for i,v in enumerate(ref,1)]
                else:
                    if ref!=results:
                        raise CaseIssue('proof-enabled and reference query verdicts disagree')
                    for q,v in zip(row['queries'],results):
                        q.update(verdict=v,status=v)
                    for unsat,(i,lo,hi) in enumerate(terms,1):
                        q=row['queries'][i-1]; q.update(unsatOrdinal=unsat,**retain(buf,lo,hi,rounddir,ordinal,objects))
                        if q['status']=='proved':
                            q['verification']='native-ff-replay' if strict else 'separate-process-verdict-only'


def main():
    exe=Path(sys.argv[1]); ordinal=int(sys.argv[2]); cohort,seed,selection_hash=sys.argv[3:]
    rd=Path.cwd(); os.umask(0o077)
    require(exe.is_absolute() and exe.resolve(strict=True)==exe and stat.S_ISREG(exe.stat().st_mode) and not exe.stat().st_mode & 0o022 and os.access(exe,os.X_OK),'invalid host executable')
    require(ordinal>=0 and list(COHORTS)[ordinal%len(COHORTS)]==cohort and rd.name=='work' and rd.parent.name==str(ordinal),'wrong certificate slot')
    raw=(rd/'selection.json').read_bytes(); s=json.loads(raw); cases=s['cases']; root=Path(s['root'])
    require(hashlib.sha256(raw).hexdigest()==selection_hash and s['cohort']==cohort and s['seed']==seed and root.resolve(strict=True)==root and len(cases)==len({r['path'] for r in cases})==COHORTS[cohort][0],'wrong selection')
    solver_stamp=stamp(exe); solver_hash=hashfile(exe); rules,restrict=sandbox(exe)
    with tempfile.TemporaryFile() as out:
        r=subprocess.run([str(exe),'--version'],stdin=subprocess.DEVNULL,stdout=out,stderr=out,preexec_fn=restrict,env={},timeout=10)
        require(r.returncode==0 and 0<out.tell()<256,'solver version failed'); out.seek(0); version=out.read().decode().strip()
    require(version.startswith('Z3 version '),'not the configured Z3 CLI')
    strict=False
    if cohort=='qfff':
        with tempfile.TemporaryFile() as script,tempfile.TemporaryFile() as out:
            script.write(b'(help)\n'); script.seek(0); capture(exe,restrict,script,out,False,time.monotonic()+10)
            out.seek(0); help_text=out.read(MIB)
            require(re.search(rb'\(get-proof[ )]',help_text) and len(help_text)<MIB,'missing native proof interface')
            strict=bool(re.search(rb'\(ff-check-native-proof[ )]',help_text))
    (rd/'objects').mkdir(mode=0o700)
    deadline=time.monotonic()+COHORTS[cohort][1]; objects={}; counts=collections.Counter(); attempted=checked=0
    need_example=not (rd.parent.parent/'example').exists()
    ledger=rd/'cases.jsonl'
    with ledger.open('x') as log:
        for entry in cases:
            name=entry['path']; path=root/name
            require(not Path(name).is_absolute() and '..' not in Path(name).parts and path.resolve(strict=True)==path and path.is_file() and path.stat().st_nlink==1,'aliased input')
            require(stamp(exe)==solver_stamp,'solver changed during certificate production')
            row={'path':name,'sha256':entry['sha256'],'interactive':cohort=='fstar-build','queries':[]}
            try:
                if time.monotonic()>=deadline:
                    raise CaseIssue('cohort-time-limit')
                fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
                with os.fdopen(fd,'rb') as f:
                    info=os.fstat(f.fileno())
                    require(stat.S_ISREG(info.st_mode) and info.st_nlink==1 and info.st_uid==os.getuid(),'untrusted input file')
                    if info.st_size>INPUT:
                        raise CaseIssue('input-size-limit')
                    data=f.read(info.st_size+1)
                    require(len(data)==info.st_size,'input changed size')
                require(hashlib.sha256(data).hexdigest()==entry['sha256'],'solver input digest mismatch')
                attempted+=1
                measure(exe,restrict,rd,ordinal,objects,data,strict,min(deadline,time.monotonic()+CASE_TIME),row)
                row['status']='complete'
            except CaseIssue as e:
                reason=str(e)
                row.update(status='incomplete',reason=reason); counts['incompleteFiles']+=1
                category=reason if reason in ('cohort-time-limit','input-size-limit','timeout','solver output limit') else 'input-or-solver-error'
                counts[category]+=1
                counts['uncertifiedQueriesWithoutVerdict']+=row.get('expectedQueries',0)-len(row['queries'])
            for q in row['queries']:
                counts[q['status']]+=1
                checked+=q.get('verification')=='native-ff-replay'
                if need_example and q['status']=='proved':
                    example=rd/'example'; example.mkdir(mode=0o700)
                    os.link(rd/q['artifact'],example/'proof.smt2')
                    with (example/'input.smt2').open('xb') as f:
                        f.write(data); f.flush(); os.fsync(f.fileno())
                    with (example/'binding.json').open('x') as f:
                        json.dump({'ordinal':ordinal,'seed':seed,'cohort':cohort,'path':name,'inputSha256':entry['sha256'],
                                   'corpusCommit':s['corpusCommit'],'selectionSha256':selection_hash,'solverSha256':solver_hash,
                                   'solverVersion':version,'producerSha256':hashfile(Path(__file__)),
                                   'query':{**q,'artifact':'proof.smt2'}},f)
                        f.flush(); os.fsync(f.fileno())
                    need_example=False
            log.write(json.dumps(row,separators=(',',':'))+'\n'); log.flush()
        os.fsync(log.fileno())
    require(stamp(exe)==solver_stamp,'solver changed during certificate production')
    os.close(rules)
    receipt={'kind':'native-z3-terms','scope':'Separate Z3 processes cross-check query verdicts (same implementation). Not Pulse ACCEPT or a proof of Z3.',
             'ordinal':ordinal,'seed':seed,'cohort':cohort,'corpusCommit':s['corpusCommit'],'selectionSha256':selection_hash,
             'caseLedgerSha256':hashfile(ledger),'producerSha256':hashfile(Path(__file__)),
             'solver':{'path':str(exe),'sha256':solver_hash,'version':version,'ffNativeReplayRequested':strict,'referenceSearchSeed':1,'proofSearchSeed':0},
             'independentInputOracle':'pinned generator exhaustive over all (x,y)' if cohort=='qfff' else None,
             'selected':len(cases),'attempted':attempted,'proved':counts['proved'],'proofChecked':checked,'distinctProofs':len(objects),
             'artifactBytes':sum(objects.values()),'counts':dict(counts),'limits':{'queryMs':CHECK_MS,'caseSeconds':CASE_TIME,'roundSeconds':COHORTS[cohort][1],
             'outputBytesPerProcess':OUTPUT,'proofBytes':TERM,'retainedProofBytesPerRound':RETAIN,'addressSpaceBytes':2*1024*MIB,'retainedRounds':len(COHORTS)}}
    with (rd/'receipt.json').open('x') as f:
        json.dump(receipt,f); f.write('\n'); f.flush(); os.fsync(f.fileno())


if __name__=='__main__':
    main()
