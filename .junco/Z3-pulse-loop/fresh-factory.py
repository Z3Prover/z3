"""Private Pulse service entry: delete only this factory's previous run; there is no resume mode."""
import fcntl
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys

ROOT = Path('/btrfs/z3-proof-factory')
WORKFLOW = Path(__file__).resolve().parent


def require(value, message):
    if not value:
        raise ValueError(message)


def owned_dir(p):
    s = p.lstat()
    require(stat.S_ISDIR(s.st_mode) and s.st_uid == os.getuid() and p.resolve(strict=True) == p,
            f'not an owned canonical directory: {p}')


def exact_marker(p, value):
    fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, 'rb') as f:
        s = os.fstat(fd)
        require(stat.S_ISREG(s.st_mode) and s.st_uid == os.getuid() and s.st_nlink == 1 and f.read(4096) == value.encode(), f'wrong factory marker: {p}')


def purge(p):
    if not os.path.lexists(p):
        return
    owned_dir(p)
    mounts = subprocess.check_output(['findmnt','-rn','-o','TARGET'],text=True).splitlines()
    require(not any(m == str(p) or m.startswith(str(p) + '/') for m in mounts), 'nested mount in old factory state')
    # btrfs snapshots can be read-only. Delete only verified subvolumes inside the dedicated root.
    raw = subprocess.check_output(['find',p,'-xdev','-depth','-type','d','-inum','256','-print0'])
    for name in filter(None, raw.split(b'\0')):
        q = Path(os.fsdecode(name));require(q == p or p in q.parents, 'subvolume escaped state')
        if subprocess.run(['btrfs','subvolume','show',q],capture_output=True).returncode == 0:
            subprocess.run(['btrfs','subvolume','delete',q],check=True)
    if p.exists():
        shutil.rmtree(p)


def reset(root, repo):
    require(root.is_absolute() and repo.is_absolute() and repo.name == 'private-proof-source' and root not in repo.parents and repo not in root.parents,'invalid factory layout')
    owned_dir(repo.parent)
    identity = f'private-proof-factory-v1\n{root}\n{repo}\n'
    marker = root / '.factory-owner'
    if not os.path.lexists(root):
        require(not os.path.lexists(repo), 'refusing pre-existing private source')
        root.mkdir(mode=0o700)
        with marker.open('x') as f:f.write(identity)
    owned_dir(root);require(root.stat().st_mode & 0o077 == 0,'factory root is not private');exact_marker(marker,identity)
    # Lock the directory itself; keep the FD across exec so a second start cannot erase a live run.
    lock = os.open(root,os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY)
    try:
        fcntl.flock(lock,fcntl.LOCK_EX | fcntl.LOCK_NB)
        if os.path.lexists(repo):
            owned_dir(repo);exact_marker(repo/'.factory-source',identity);purge(repo)
        for name in ('state','worker','tmp','sessions'):
            purge(root/name)
        repo.mkdir(mode=0o700)
        with (repo/'.factory-source').open('x') as f:f.write(identity)
        for name in ('state','worker','tmp','sessions'):(root/name).mkdir(mode=0o700)
        os.set_inheritable(lock,True)
        return lock
    except BaseException:
        os.close(lock);raise


def main():
    if sys.argv[1:] != ['--allow-paid']:
        raise SystemExit('Usage: fresh-factory.py --allow-paid (private agents only; no publisher)')
    os.umask(0o077)
    assets = Path(os.environ['PULSE_DISCOVERY_ASSETS']);owned_dir(assets)
    require(assets.name == 'pulse-discovery-assets','wrong discovery assets')
    repo = assets.parent/'private-proof-source'
    lock = reset(ROOT,repo)
    def git(*args):
        return subprocess.check_output(['/usr/bin/git','--no-replace-objects','-c','core.hooksPath=/dev/null','-c','gc.auto=0','-c','commit.gpgSign=false','-C',repo,*args],text=True).strip()
    git('init','--initial-branch=proof-run','--template=','-q')
    # The marker is deliberately not part of proof source, tracked files or agent edits.
    (repo/'.git/info').mkdir(exist_ok=True)
    (repo/'.git/info/exclude').write_text('/.factory-source\n')
    git('config','user.name','Private proof factory');git('config','user.email','proof@localhost');git('config','push.default','nothing')
    branch = 'feat/fstar-independent-proof-checker'
    git('fetch','-q','--no-tags','--no-recurse-submodules','https://github.com/Z3Prover/z3.git',f'refs/heads/{branch}:refs/heads/official-branch')
    # The branch tip is the reviewed upstream, the input and the parent: no fork, no rebase.
    M = H = P = git('rev-parse','official-branch')
    git('switch','--no-track','-C','proof-run',M)
    require(not git('remote') and not git('status','--porcelain','--untracked-files=all'),'source not private and clean')
    git('update-ref',f'refs/pulse/parents/{H}/{M}',P,'')
    os.environ.update(Z3_PULSE_LOOP_REPO=str(repo),Z3_PULSE_LOOP_STATE=str(ROOT/'state'),Z3_PULSE_LOOP_BASE=P,
                      PULSE_PARENT=json.dumps(dict(H=H,M=M,P=P)),BTRFS_ROOT=str(ROOT/'worker'),TMPDIR=str(ROOT/'tmp'))
    bun=shutil.which('bun');require(bun,'missing Bun')
    print(f'Fresh private run at {P} ({branch}); no old proof, SQLite or checker cache reused',flush=True)
    os.execv(bun,[bun,'run',str(WORKFLOW/'continuous.ts')])

if __name__ == '__main__':
    main()
