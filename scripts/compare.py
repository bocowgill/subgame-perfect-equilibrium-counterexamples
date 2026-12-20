#!/usr/bin/env python3
"""Use Lean's bundled Comparator to compare the compiled statement closures.

The separate signature exports come from the types of the actual compiled
Challenge and Solution declarations. Temporary audit axioms are confined to
.scratch and are not imported by the proof. The full export/kernel check is
performed by Palomar's official preflight.
"""
from pathlib import Path
import fcntl
import json
import os
import signal
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[1]
packages = Path(os.environ.get('FC_PACKAGES', root / '.lake/packages')).expanduser()
bin_dir = Path(os.environ.get('LEAN_HOME', Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0')) / 'bin'
scratch = root / '.scratch'
objects = scratch / 'lib'
lock = (scratch / 'serial.lock').open('w')
fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str, [objects, *sorted(packages.glob('*/.lake/build/lib/lean'))])))
env.pop('LEAN_SYSROOT', None)
config = json.loads((root / 'comparator.json').read_text())
targets = config['theorem_names']
audit_names = ['LocalAudit.' + n.split('.')[-1] for n in targets]
axioms = config['permitted_axioms']
primitives = ['Nat.add', 'Nat.sub', 'Nat.mul', 'Nat.pow', 'Nat.gcd', 'Nat.div', 'Nat.mod', 'Nat.beq', 'Nat.ble', 'Nat.land', 'Nat.lor', 'Nat.xor', 'Nat.shiftLeft', 'Nat.shiftRight', 'String.ofList', 'Char.ofNat', 'List', 'eagerReduce', 'Nat', 'String', 'String.mk', 'Char', 'optParam', 'autoParam', 'semiOutParam', 'outParam']
end = time.monotonic() + 240
current = None

def record(**entry):
    with (scratch / 'pids.jsonl').open('a') as log:
        log.write(json.dumps(entry) + '\n')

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

def run(cmd, label, output=None):
    global current
    if time.monotonic() >= end:
        sys.exit('comparison elapsed limit')
    current = subprocess.Popen(cmd, cwd=root, env=env, start_new_session=True, stdout=output)
    print('checking', label, 'pid', current.pid, flush=True)
    record(parent=os.getpid(), child=current.pid, module=label, start=time.time())
    try:
        status = current.wait(timeout=min(120, max(.1, end-time.monotonic())))
    except subprocess.TimeoutExpired:
        halt()
        sys.exit('comparison time limit')
    finally:
        if current.poll() is not None:
            record(exited=current.pid, status=current.returncode, end=time.time())
    if status:
        sys.exit(status)

# Separate processes keep memory usage below the two-environment comparison.
for mod in ['Challenge', 'Solution']:
    signature = 'Audit' + mod
    pairs = ',\n    '.join(f'(`{source}, `{name})' for source, name in zip(targets, audit_names))
    src = scratch / (signature + '.lean')
    src.write_text(f'''module
public import {mod}
public meta import Lean
open Lean Elab Command
public section
run_cmd do
  let pairs := #[{pairs}]
  for (source, name) in pairs do
    let info ← getConstInfo source
    liftCoreM <| addDecl (.axiomDecl {{ name, levelParams := info.levelParams, type := info.type, isUnsafe := false }})
''')
    run([str(bin_dir / 'lean'), '-j1', '-M3072', '-DwarningAsError=true', '-o', str(objects / (signature + '.olean')), str(src.relative_to(root))], signature)
    with (scratch / (signature + '.ndjson')).open('w') as out:
        run([str(bin_dir / 'leanexport'), signature, '--', *audit_names, *axioms, *primitives, 'Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind'], 'export ' + signature, out)

comparison = scratch / 'CompareExports.lean'
comparison.write_text('''module
public meta import Lean
public meta import Lake.Check.Compare
open Lean Elab Command
run_cmd do
  let ce ← liftIO <| LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk ".scratch/AuditChallenge.ndjson" .read)
  let se ← liftIO <| LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk ".scratch/AuditSolution.ndjson" .read)
  let targets := #[TARGETS]
  let primitives := #[PRIMITIVES]
  match Lake.Check.compareAt ce se targets #[] primitives with
  | .ok _ => logInfo "Comparator's exact comparison accepted the eight compiled statement closures."
  | .error err => throwError "{err}"
'''.replace('TARGETS', ', '.join('`'+x for x in audit_names+axioms)).replace('PRIMITIVES', ', '.join('`'+x for x in primitives)))
run([str(bin_dir / 'lean'), '-j1', '-M3072', '-DwarningAsError=true', str(comparison.relative_to(root))], 'CompareExports')
