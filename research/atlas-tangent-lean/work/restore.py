# /// script
# requires-python = ">=3.12"
# ///
"""Export a portable private source tree with no Lean build products."""
import argparse
import io
import json
from pathlib import Path
import subprocess
import tarfile

UNIT = Path(__file__).resolve().parents[1]
REPO = UNIT.parents[1]
PREFIX = "research/atlas-tangent-lean"


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", "-C", REPO, *args])


def unpack(tree: str, dest: Path) -> None:
    archive = git("archive", "--format=tar", tree)
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as files:
        files.extractall(dest, filter="data")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="A new directory")
    parser.add_argument("--revision", default="HEAD", help="Commit containing this unit")
    args = parser.parse_args()
    revision = git("rev-parse", "--verify", "--end-of-options",
                   args.revision + "^{commit}").decode().strip()
    target = args.destination.resolve()
    target.mkdir(parents=True, exist_ok=False)
    unpack(f"{revision}:{PREFIX}", target)
    out = target / "output"
    packages = json.loads((out / "lake-manifest.json").read_text())["packages"]
    inventory = json.loads((target / "input/dependency.json").read_text())["package"]
    trees = {(p["name"], p["revision"]): p["tree"] for p in inventory}
    overrides = []
    for dep in packages:
        name = dep["name"]
        if name in {"nonzero_qft", "positive_fourth"}:
            tree = f'{dep["rev"]}:{dep["subDir"]}'
            if git("rev-parse", "--verify", tree).decode().strip() != trees[name, dep["rev"]]:
                raise ValueError(f"Incorrect source tree for {name}")
            relative = "source/" + name
            unpack(tree, out / relative)
        elif name == "research_atlas_comparator":
            relative = "../input/atlas/lean"
        else:
            continue
        entry = {k: dep[k] for k in ("name", "scope", "inherited", "configFile", "manifestFile")}
        overrides.append(dict(entry, type="path", dir=relative))
    if len(overrides) != 3:
        raise ValueError("Incomplete private dependency set")
    # Retain a relative copy outside the cache so the overrides survive a clean build.
    text = json.dumps(dict(schemaVersion="1.2.0", packages=overrides), indent=2) + "\n"
    (out / "source/package-overrides.json").write_text(text)
    (out / ".lake").mkdir()
    (out / ".lake/package-overrides.json").write_text(text)
    print(f"Exported {revision} and the pinned private dependencies to {target}")


if __name__ == "__main__":
    main()
