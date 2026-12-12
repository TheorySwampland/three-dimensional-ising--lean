"""Summarize declarations in the NDJSON export. No Lean code is executed."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

unit = Path(__file__).resolve().parents[2]
script = (unit / "output/export-proof").read_text()
ns = re.search(r"^ns=(\S+)", script, re.M).group(1)
roots = [ns + "." + name for name in re.findall(r'"\$ns\.([^"]+)"', script)]
inputs = [ns + "." + name for name in [
    "CriticalState.hasSupervolumeSusceptibility",
    "CriticalState.hasFourthCumulantBound",
    "DSS.covariance_le_zero_field",
    "CriticalState.exists_fourthTangent_of_deficit",
    "IsProbeTangent.probe_secondMoment_pos",
    "boxExpectation_le_sum_pair",
]]
expected = {"propext", "Classical.choice", "Quot.sound"}
parts = set()
for name in roots + inputs + sorted(expected):
    while name:
        parts.add(name)
        name = name.rpartition(".")[0]

# Keep just the name prefixes needed to resolve our targets.
names = {0: ""}
theorems = set()
axioms = set()
counts = Counter()
digest = sha256()
path = Path(sys.argv[1])
with path.open("rb") as stream:
    for line_number, line in enumerate(stream, 1):
        digest.update(line)
        if line.startswith((b'{"ie":', b'{"il":')):
            continue
        obj = json.loads(line)
        if "meta" in obj:
            meta = obj["meta"]
        elif "in" in obj and "str" in obj:
            part = obj["str"]
            if part["pre"] in names:
                prefix = names[part["pre"]]
                full = (prefix + "." if prefix else "") + part["str"]
                if full in parts:
                    names[obj["in"]] = full
        elif "thm" in obj:
            counts["thm"] += 1
            if (name := names.get(obj["thm"]["name"])) is not None:
                theorems.add(name)
        elif "axiom" in obj:
            counts["axiom"] += 1
            axioms.add(names[obj["axiom"]["name"]])
        elif "def" in obj:
            counts["def"] += 1
        elif "opaque" in obj:
            counts["opaque"] += 1

if missing := set(roots + inputs) - theorems:
    raise SystemExit(f"Absent declarations {sorted(missing)}")
if axioms != expected:
    raise SystemExit(f"Unexpected axiom list {sorted(axioms)}")
print(json.dumps(dict(meta=meta, sha256=digest.hexdigest(), bytes=path.stat().st_size,
                      lines=line_number, roots=roots, checked_dependencies=inputs,
                      counts=counts, axioms=sorted(axioms)), indent=2))
