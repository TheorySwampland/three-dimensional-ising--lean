# /// script
# requires-python = ">=3.11"
# ///
"""Compare the two Challenge exports with an isolated, Atlas-only build."""
import filecmp
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

UNIT = Path(__file__).resolve().parents[1]
OUT = UNIT / "output"
ATLAS = UNIT / "input/atlas/lean"
VENDOR = OUT / "vendor/cqc"
OLD = "e5a34e26ae0366de23e08877285e1eeea9ee1fdf"


def read_json(path):
    return json.loads(path.read_text())


def lake(where, *args, stdout=None):
    subprocess.run(["lake", *args], check=True, cwd=where,
                   env={**os.environ, "LEAN_NUM_THREADS": "1"}, stdout=stdout)


def setup(root):
    # Use only the challenge-side version of ConstructiveQFT. Do not put
    # the proofs, the four newer definitions, or their oleans on this path.
    shutil.copytree(ATLAS, root, dirs_exist_ok=True, ignore=shutil.ignore_patterns(".lake"))
    old = root / "cqc"
    for line in (VENDOR / "BLOB").read_text().splitlines():
        revision, blob, name = line.split()
        if revision != OLD:
            continue
        dest = old / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        content = (VENDOR / name).read_bytes()
        digest = hashlib.sha1(b"blob %d\0" % len(content) + content).hexdigest()
        if digest != blob:
            raise ValueError(name)
        dest.write_bytes(content)
    if len(list(old.rglob("*.lean"))) != 5:
        raise ValueError("Expected exactly five old ConstructiveQFT modules")
    overrides = OUT / ".lake/package-overrides.json"
    external = {}
    if overrides.is_file():
        external = {p["name"]: (OUT / p["dir"]).resolve()
                    for p in read_json(overrides)["packages"] if p["type"] == "path"}
    entries = []
    for dep in read_json(ATLAS / "lake-manifest.json")["packages"]:
        name = dep["name"]
        if name == "constructive_qft_comparator":
            if dep["rev"] != OLD:
                raise ValueError("Wrong Atlas foundation pin")
            path = old
        else:
            path = external.get(name, OUT / ".lake/packages" / name / (dep["subDir"] or ""))
            head = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
            if head != dep["rev"]:
                raise ValueError(f"Wrong revision for {name}")
        entry = {k: dep[k] for k in ("name", "scope", "inherited", "configFile", "manifestFile")}
        entries.append(dict(entry, type="path", dir=str(path)))
    (root / ".lake").mkdir()
    (root / ".lake/package-overrides.json").write_text(
        json.dumps(dict(schemaVersion="1.2.0", packages=entries), indent=2) + "\n")


def main():
    root = Path(tempfile.mkdtemp(prefix="reference-", dir=OUT / ".lake"))
    setup(root)
    print("Original Atlas input, five old ConstructiveQFT modules, pinned public dependencies.", flush=True)
    print(f"ConstructiveQFT commit {OLD}", flush=True)
    for n in (89, 13):
        config = read_json(OUT / f"comparator-{n}.json")
        module = config["challenge_module"]
        print(f"#{n} {module}", flush=True)
        lake(root, "build", "+" + module)
        exports = []
        for label, where in [("isolated", root), ("project", OUT)]:
            export = root / ".lake" / f"{label}-{n}.ndjson"
            with export.open("wb") as fd:
                lake(where, "env", "leanexport", module, "--", "Quot", "Quot.mk", "Quot.lift",
                     "Quot.ind", *config["theorem_names"], stdout=fd)
            with export.open("rb") as fd:
                if sum(1 for _ in fd) < 2:
                    raise ValueError("Empty challenge export")
                fd.seek(0)
                digest = hashlib.file_digest(fd, "sha256").hexdigest()
            print(f"{label} {export.stat().st_size} bytes SHA-256 {digest}", flush=True)
            exports.append(export)
        if not filecmp.cmp(*exports, shallow=False):
            raise ValueError(f"Different exports for #{n}")
        print(f"#{n} identical challenge exports.", flush=True)


if __name__ == "__main__":
    main()
