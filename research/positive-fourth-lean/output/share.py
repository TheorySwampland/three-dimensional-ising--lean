"""Use an existing checked-out A/B project as a read-only source of Lean imports."""
from pathlib import Path
import argparse
import json
import subprocess

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("base", nargs="?", type=Path, default=root / "../../nonzero-qft/output")
args = parser.parse_args()
base = args.base.resolve()
lake = root / ".lake"
lake.mkdir(exist_ok=True)
manifest = json.loads((root / "lake-manifest.json").read_text())
deps = {p["name"]: p for p in manifest["packages"]}

def git(path, *options):
    return subprocess.check_output(["git", "-C", path, *options], text=True).strip()

def require(condition, message):
    if not condition:
        raise SystemExit(message)

require((root / "lean-toolchain").read_bytes() == (base / "lean-toolchain").read_bytes(),
        "The Lean toolchain differs from that of A/B.")
rev = deps["nonzero_qft"]["rev"]
subdir = deps["nonzero_qft"]["subDir"]
require(git(base, "rev-parse", "--show-prefix").rstrip("/") == subdir,
        "Point this helper at the original nonzero-qft/output checkout.")
require(not git(base, "diff", "--name-only", rev, "--", "."),
        f"Tracked A/B sources differ from {rev}.")
require(not git(base, "ls-files", "--others", "--exclude-standard", "--", "*.lean"),
        "Untracked Lean files in A/B.")
for module in ("NonGaussianQFT/Growth", "NonGaussianQFT/Power", "NonzeroQFT/GriffithsBox"):
    require((base / ".lake/build/lib/lean" / (module + ".olean")).is_file(),
            f"Missing A/B cache for {module}.")
overrides = json.loads((base / ".lake/package-overrides.json").read_text())
paths = {p["name"]: (base / p["dir"]).resolve() for p in overrides["packages"]}
paths["nonzero_qft"] = base
for name, dep in deps.items():
    if name not in paths:
        paths[name] = base / ".lake/packages" / name / (dep["subDir"] or "")
    if name != "nonzero_qft":
        require(git(paths[name], "rev-parse", "HEAD") == dep["rev"], f"Wrong revision for {name}.")

entries = []
for name, dep in deps.items():
    entry = {k: dep[k] for k in ("name", "scope", "inherited", "configFile", "manifestFile")}
    entries.append(dict(entry, type="path", dir=str(paths[name])))
(lake / "package-overrides.json").write_text(
    json.dumps(dict(schemaVersion="1.2.0", packages=entries), indent=2) + "\n")
print(f"Configured {len(entries)} local dependencies for {root.name}.")
