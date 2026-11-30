from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.request import urlopen
import hashlib
import json
import re
import sys
import time

ATLAS = 'Deicyde/atlas-lean/035e1808ca0c8983682b74153a02628d616d77ce/'
RAW = 'https://raw.githubusercontent.com/'
paths = set(Path('tree.paths').read_text().splitlines())
roots = set(sys.argv[1:])
source = Path('src')
known = ('Mathlib', 'Lean', 'Init', 'Std', 'Lake', 'Batteries', 'Aesop', 'Qq', 'Plausable', 'ProofWidgets', 'ImportGraph', 'LeanSearchClient')
manifest = {item['name']: item for item in json.loads(Path('sample/lake-manifest.json').read_text())['packages']}
external_projects = {'Physlib': 'Physlib', 'CSLib': 'cslib'}
import_re = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Z][A-Za-z_0-9\'.]*)',re.M)

def fetch_one(module):
    relative = module.replace('.','/') + '.lean'
    path = source / relative
    prefix = module.split('.')[0]
    if prefix in known:
        return module, None, None
    if relative in paths:
        upstream = ATLAS + relative
    elif prefix == 'Code' and ('Atlas/StatisticalMechanics/' + relative) in paths:
        upstream = ATLAS + 'Atlas/StatisticalMechanics/' + relative
    elif prefix in external_projects:
        dep = manifest[external_projects[prefix]]
        upstream = dep['url'].removeprefix('https://github.com/').removesuffix('.git') + '/' + dep['rev'] + '/' + relative
    else:
        raise RuntimeError(f'Unknown module: {module}')
    if not path.exists():
        for attempt in range(3):
            try:
                with urlopen(RAW + upstream, timeout=18) as response:
                    data = response.read()
                break
            except Exception:
                if attempt == 2:
                    raise RuntimeError(f'Failed to fetch {module}: {upstream}')
                time.sleep(attempt + 1)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    body = path.read_bytes()
    imports = sorted(set(import_re.findall(body.decode())))
    return module, imports, {'source': upstream, 'sha256': hashlib.sha256(body).hexdigest()}

work = roots
all_modules = {}
provenance = {}
with ThreadPoolExecutor(max_workers=10) as executor:
    while work:
        print(f'visiting {len(work)} unique modules, {len(all_modules)} already visited', flush=True)
        for module, imports, origin in executor.map(fetch_one, sorted(work)):
            all_modules[module] = imports
            if origin is not None:
                provenance[module] = origin
        work = {imp for imports in all_modules.values() if imports for imp in imports} - all_modules.keys()
        meta = {'roots': sorted(roots), 'modules': all_modules, 'provenance': provenance}
        dest = Path('closure.json'); pending = dest.with_suffix('.json.tmp')
        pending.write_text(json.dumps(meta, indent=2, sort_keys=True) + '\n'); pending.replace(dest)
print(f'Source footprint: {len(provenance)} modules ({sum((source / (m.replace(".","/") + ".lean")).stat().st_size for m in provenance):,} bytes)', flush=True)
print(Counter(m.split('.')[0] for m in provenance), flush=True)
