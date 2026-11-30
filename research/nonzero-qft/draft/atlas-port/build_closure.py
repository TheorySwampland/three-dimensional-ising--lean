from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import sys
import time

args = argparse.ArgumentParser()
args.add_argument('roots', nargs='+')
args.add_argument('--jobs', type=int, default=1)
args.add_argument('--prepare-only', action='store_true')
args = args.parse_args()
root = Path.cwd()
closure = json.loads((root / 'closure.json').read_text())
graph = closure['modules']
source = root / 'src'
port = root / 'port'
build = root / 'build'
logs = root / 'logs'
logs.mkdir(exist_ok=True)
project_path = os.environ.get('LEAN_PATH', '')
env = dict(os.environ, LEAN_PATH=f'{build}:{project_path}')
import_line = re.compile(r'^(?:public |meta )?import\s+[^\n]+', re.M)
module_line = re.compile(r'^module\s*(?:--.*)?$', re.M)

def path_of(base, mod, ext):
    return base / (mod.replace('.', '/') + ext)

def prepare(mod):
    target = path_of(port, mod, '.lean')
    if target.exists():
        return target
    data = path_of(source, mod, '.lean').read_text()
    if not module_line.search(data):
        data = re.sub(r'^import ', 'public import ', data, flags=re.M)
        boundary = list(import_line.finditer(data))[-1].end()
        data = 'module\n\n' + data[:boundary] + '\n\n@[expose] public section' + data[boundary:] + '\nend\n'
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(data)
    return target

def dependencies(mod, acc):
    if mod in acc:
        return
    if mod not in graph:
        raise RuntimeError('missing dependency ' + mod)
    acc.add(mod)
    for dep in graph[mod] or []:
        dependencies(dep, acc)

pending = set()
for arg in args.roots:
    dependencies(arg, pending)
pending = {m for m in pending if graph[m] is not None}

if args.prepare_only:
    for mod in sorted(pending):
        prepare(mod)
    sys.exit(0)

if not project_path:
    sys.exit('Set LEAN_PATH from the project Lake environment.')

def build_one(mod):
    src = prepare(mod)
    out = path_of(build, mod, '.olean')
    deps = [path_of(build, d, '.olean') for d in graph[mod] if graph[d] is not None]
    if out.exists() and out.stat().st_mtime > max([src.stat().st_mtime] + [p.stat().st_mtime for p in deps]):
        return 0, 'cached'
    out.parent.mkdir(parents=True, exist_ok=True)
    log = logs / (mod + '.log')
    started = time.monotonic()
    with log.open('w') as f:
        run = subprocess.run(['lean', '+leanprover/lean4:v4.37.0-rc1', '--root=port',
            '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-o', str(out), str(src)],
            env=env, stdout=f, stderr=subprocess.STDOUT)
    return run.returncode, f'{time.monotonic()-started:.1f}s, log {log}'

done = {m for m in graph if graph[m] is None}
failed = set()
print(f'Building {len(pending)} source modules, up to {args.jobs} jobs', flush=True)
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    active = {}
    while pending or active:
        ready = sorted(m for m in pending if set(graph[m]) <= done)
        for mod in ready[:args.jobs - len(active)]:
            pending.remove(mod)
            active[pool.submit(build_one, mod)] = mod
        if not active:
            break
        batch, _ = wait(active, return_when=FIRST_COMPLETED)
        for job in batch:
            mod = active.pop(job)
            code, detail = job.result()
            print(f'{"ERROR" if code else "OK"} {mod} {detail}', flush=True)
            (failed if code else done).add(mod)
print(f'{len(failed)} failures and {len(pending)} blocked modules', flush=True)
sys.exit(bool(failed or pending))
