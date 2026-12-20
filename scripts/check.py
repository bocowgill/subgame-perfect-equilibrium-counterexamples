#!/usr/bin/env python3
"""Replay the pinned release in a prepared Mathlib cache, serially."""
from pathlib import Path
import argparse
import fcntl
import json
import os
import re
import signal
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[1]
packages = Path(os.environ.get('FC_PACKAGES', root / '.lake/packages')).expanduser()
lean = Path(os.environ.get('LEAN_HOME', Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0')) / 'bin/lean'
assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=packages / 'mathlib', text=True).strip() == '56a005855ea17e0b0958f73ec801ae140b0a1679'
args = argparse.ArgumentParser()
args.add_argument('targets', nargs='*', default=['Solution', 'Challenge'])
args.add_argument('--seconds', type=int, default=240)
args.add_argument('--force', action='store_true')
opt = args.parse_args()
scratch = root / '.scratch'
scratch.mkdir(exist_ok=True)
lock = (scratch / 'serial.lock').open('w')
fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
objects = scratch / 'lib'
objects.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str, [objects, *sorted(packages.glob('*/.lake/build/lib/lean'))])))
env.pop('LEAN_SYSROOT', None)
end = time.monotonic() + opt.seconds
current = None
log = scratch / 'pids.jsonl'

def entry(**record):
    with log.open('a') as out:
        out.write(json.dumps(record) + '\n')

def halt(sig=None, _frame=None):
    if current is not None and current.poll() is None:
        current.terminate()
        try:
            current.wait(timeout=6)
        except subprocess.TimeoutExpired:
            current.kill()
            current.wait()
    if sig is not None:
        sys.exit(128 + sig)

for sig in (signal.SIGTERM, signal.SIGINT):
    signal.signal(sig, halt)

seen = set()

def build(name):
    global current
    if name in seen:
        return
    seen.add(name)
    file = Path(name.replace('.', '/') + '.lean')
    path = root / file
    if not path.is_file():
        return
    imports = re.findall(r'^(?:(?:public|private|meta) )*import (?:all )?(\S+)', path.read_text(), re.M)
    for dep in imports:
        build(dep)
    output = (objects / file).with_suffix('.olean')
    inputs = [path, *((objects / (dep.replace('.', '/') + '.olean')) for dep in imports if (root / (dep.replace('.', '/') + '.lean')).is_file())]
    if not opt.force and output.exists() and all(output.stat().st_mtime_ns > f.stat().st_mtime_ns for f in inputs):
        return
    output.parent.mkdir(exist_ok=True, parents=True)
    if time.monotonic() >= end:
        sys.exit('elapsed limit')
    cmd = [str(lean), '-j1', '-M3072', '-DwarningAsError=' + ('false' if name == 'Challenge' else 'true'), '-o', str(output), str(file)]
    current = subprocess.Popen(cmd, cwd=root, env=env, start_new_session=True)
    print('checking', name, 'pid', current.pid, flush=True)
    entry(parent=os.getpid(), child=current.pid, module=name, start=time.time())
    try:
        status = current.wait(timeout=min(120, max(.1, end-time.monotonic())))
    except subprocess.TimeoutExpired:
        halt()
        sys.exit('per-module or overall time limit')
    finally:
        if current.poll() is not None:
            entry(exited=current.pid, status=current.returncode, end=time.time())
    if status:
        sys.exit(status)

for target in opt.targets:
    build(target)
