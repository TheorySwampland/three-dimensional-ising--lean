"""Optional maintainer checks. Read the existing Lean indices and test Lake's path resolution only."""
from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

from assemble import HERE, PREFIX, REPO
from template import verify

require = verify.require
BASE = REPO / PREFIX["base"] / "output"
POS = REPO / PREFIX["positive"] / "output"
ATLAS = REPO / PREFIX["atlas"] / "output"
CQC = BASE / ".lake/packages/constructive_qft_comparator/lean"
RAC = ATLAS / ".lake/packages/research_atlas_comparator/lean"
PUBLIC = BASE / ".lake/package-overrides.json"


def compare_indices(files, graph, locations):
    """No .ilean bytes, private paths or individual index records are written."""
    matched = Counter()
    for mod, path in locations.items():
        root = path.split("/")[0]
        project = {"base": BASE, "positive": POS, "atlas": ATLAS}.get(root)
        if project is None:
            if path.startswith("reference/atlas/"):
                project = RAC
            elif mod in verify.REFERENCE:
                project = CQC
            else:
                project = ATLAS / "vendor/cqc"
        index = project / ".lake/build/lib/lean" / (mod.replace(".", "/") + ".ilean")
        # directImports precedes the much larger references map in the installed index format.
        with index.open("rb") as stream:
            raw = stream.read(131072)
            while b',"references":' not in raw:
                more = stream.read(131072)
                if not more:
                    break
                raw += more
        header, sep, _ = raw.partition(b',"references":')
        fields = json.loads(header + b"}" if sep else raw)
        require(fields["module"] == mod, mod)
        edges = fields["directImports"]
        require(sorted(edge[0] for edge in edges) == graph[mod], f"Direct imports differ in {mod}")
        parsed = re.findall(r"^(public )?import (all )?([\w.]+)\s*$", verify.code_only(files[path]), re.M)
        require(sorted((name, not public, bool(all_), False) for public, all_, name in parsed)
                == sorted(tuple(e) for e in edges), f"Import modifiers differ in {mod}")
        matched[root] += 1
    print(f"{sum(matched.values())} module names, imports and modifiers match the installed indices", dict(matched))


def public_package():
    data = json.loads(PUBLIC.read_bytes())["packages"]
    return {p["name"]: Path(p["dir"]) for p in data if p["type"] == "path"}


def check_public(files, graph):
    packages = public_package()
    entries = json.loads(files["record/dependency.json"])["package"]
    require({p["name"] for p in entries} == set(packages), "Unexpected local override")
    for p in entries:
        path = packages[p["name"]]
        require(path.is_absolute(), "Expected absolute read-only overrides")
        for obj, field in (("HEAD", "revision"), ("HEAD^{tree}", "tree")):
            sha = subprocess.check_output(["git", "--no-optional-locks", "-C", path, "rev-parse", obj],
                                          text=True).strip()
            require(sha == p[field], f"Unexpected {field} for {p['name']}")
        require(verify.digest((path / "LICENSE").read_bytes()) == p["license"]["sha256"], p["name"])
    for module in {child for edges in graph.values() for child in edges}:
        if module.split(".")[0] == "Mathlib":
            require((packages["mathlib"] / (module.replace(".", "/") + ".lean")).is_file(), module)
    print("Nine public package revisions, trees, license digests and explicit mathlib import paths match.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("--lake-path", action="store_true", help="macOS only, requires the existing public overrides")
    args = parser.parse_args()
    root = args.tree.resolve()
    require(root.is_relative_to(HERE) and root != HERE, "Use a preview inside this sidecar")
    files = verify.read_tree(root)
    graph, locations = verify.check(files)
    compare_indices(files, graph, locations)
    check_public(files, graph)
    if args.lake_path:
        # Lake elaborates two upstream package configurations even for a path query.
        # Give it a fresh relocated tree, leaving the source preview untouched.
        work = HERE / ".work"
        require(not work.is_symlink(), "Refusing a linked scratch directory")
        work.mkdir(mode=0o700, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="relocated source ", dir=work) as scratch:
            project = Path(scratch) / "ising-lean"
            for name, data in files.items():
                dest = project / name
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
            lake_path(project, files, locations)


def lake_path(root, files, index):
    require(sys.platform == "darwin" and shutil.which("sandbox-exec"), "Requires the macOS sandbox")
    toolchain = json.loads(files["record/dependency.json"])["toolchain"]
    prefix = Path.home() / ".elan/toolchains" / toolchain["name"].replace("/", "--").replace(":", "---")
    guard = '(version 1)(allow default)(deny network*)(deny file-write* (require-not (subpath ' + json.dumps(str(root.parent)) + ')))'
    env = {k: v for k, v in os.environ.items() if k in {"HOME", "PATH", "USER", "LANG"}}
    env.update(LEAN_NUM_THREADS="1", GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0",
               TMPDIR=str(root.parent), PATH=str(prefix / "bin") + os.pathsep + env["PATH"])

    def run(exe, *args, cwd=root):
        return subprocess.check_output(["sandbox-exec", "-p", guard, prefix / "bin" / exe, *args],
                                       cwd=cwd, text=True, env=env).strip()

    require(toolchain["commit"] in run("lean", "--version"), "Unexpected Lean")
    print(run("lake", "--version"))
    resolved = run("lean", "-j1", "--run", "check/Resolve.lean").splitlines()
    results = {}
    for line in resolved:
        mod, lib, folder = line.split("\t")
        require(mod not in results, f"Duplicate module in {lib}")
        results[mod] = folder + "/" + mod.replace(".", "/") + ".lean"
    require(results == index, "Lake did not resolve the expected modules")
    print(f"Lake resolved all {len(results)} source files at their expected locations.")
    # Test exactly the relative path example in the reader's README in a separate downstream package.
    consumer = root.parent / "consumer"
    consumer.mkdir()
    snippet = re.search(r"```toml\n(.*?)```", files["README.md"].decode(), re.S)[1]
    (consumer / "lakefile.toml").write_text('name = "consumer"\n\n' + snippet)
    (consumer / "lean-toolchain").write_bytes(files["lean-toolchain"])
    lock = json.loads(files["lake-manifest.json"])
    require(tomllib.loads(snippet)["require"] == [{"name": lock["name"], "path": "../ising-lean"}], "Example")
    for dep in lock["packages"]:
        dep["inherited"] = True
    lock["packages"].insert(0, dict(name=lock["name"], scope="", type="path", dir="../ising-lean",
                                    inherited=False, manifestFile="lake-manifest.json", configFile="lakefile.toml"))
    lock["name"] = "consumer"
    (consumer / "lake-manifest.json").write_bytes(verify.encode(lock))
    for cwd in (root, consumer):
        paths = run("lake", "--packages=" + str(PUBLIC), "--no-build", "--no-cache", "env", "sh", "-c",
                    'printf "%s\\n" "$LEAN_SRC_PATH" "$LEAN_PATH"', cwd=cwd).splitlines()
        require(len(paths) == 2, "Missing Lake search paths")
        source, binary = [{(cwd / p).resolve() for p in line.split(os.pathsep) if p} for line in paths]
        for lib in tomllib.loads(files["lakefile.toml"].decode())["lean_lib"]:
            require(root / lib["srcDir"] in source, "Missing " + lib["name"])
        allowed = [root, cwd, prefix, *public_package().values()]
        for p in source | binary:
            require(any(p.is_relative_to(d.resolve()) for d in allowed), "Search path outside the permitted set")
        require(root / ".lake/build/lib/lean" in binary, "Unexpected local build directory")
        print(f"{cwd.name} resolved all source directories with only local sources, toolchain and public dependencies.")
    require(files == verify.read_tree(root), "Workspace changed")


if __name__ == "__main__":
    main()
