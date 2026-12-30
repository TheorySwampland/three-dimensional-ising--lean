"""Assemble a private stand-alone preview. Only read pinned Git objects, never invoke Lean or a remote."""
from __future__ import annotations

import argparse
from hashlib import sha256
import io
import json
import os
import posixpath
from pathlib import Path
import re
import subprocess
import tarfile
import tomllib
import zipfile

from template import verify

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
CQC = REPO.parents[1] / "constructive-qft--comparator"
RAC = REPO.parents[1] / "research-atlas-comparator"
PIN = json.loads((HERE / "pin.json").read_bytes())
UNIT = {"base": "nonzero-qft", "positive": "positive-fourth-lean", "atlas": "atlas-tangent-lean"}
PREFIX = {k: f"research/{unit}" for k, unit in UNIT.items()}
DOC = "doc/non-gaussian-limit"
CQC_MODEL = "ConstructiveQFT/Model/Ising3D"
CQC_REF = {
    f"{CQC_MODEL}/ScalingLimit/Challenge.lean": "6084fd2b2bf1b695614ec7791f07b79dc0c75912",
    f"{CQC_MODEL}/ScalingLimit/Auxiliary/NonGaussianity.lean": "a7c66f7b100a99c7dbba269179c682b33e59ab8b",
}
RULES = ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]
# Recorded unit configurations that are no longer distributed. Read only to match the recorded source hashes.
CONFIG = {"positive": ["comparator-a.json", "comparator-b.json", "comparator-marginal.json"],
          "atlas": ["comparator-89.json", "comparator-13.json"]}
require = verify.require


def git(*args, repo=REPO):
    return subprocess.check_output(["git", "--no-optional-locks", "-C", repo, *args],
                                   env={**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_TERMINAL_PROMPT": "0"})


def oid(spec, repo=REPO):
    return git("rev-parse", "--verify", "--end-of-options", spec, repo=repo).decode().strip()


def archive(spec, *paths):
    """Same Git tree extraction as the Atlas restore helper, selecting files before writing any bytes."""
    tar = git("archive", "--format=tar", spec, "--", *paths)
    data = {}
    with tarfile.open(fileobj=io.BytesIO(tar), mode="r:") as archive_file:
        for member in archive_file:
            if member.isdir():
                continue
            require(member.isfile() and member.name not in data, member.name)
            verify.valid_path(member.name)
            data[member.name] = archive_file.extractfile(member).read()
    return data


def output(key, rev="archive"):
    return f"{PIN[key][rev]}:{PREFIX[key]}/output"


def check_pins():
    for key in UNIT:
        require(oid(output(key)) == PIN[key]["output_tree"], key)
    base, pos, atlas = (PIN[k] for k in UNIT)
    for name in ("NonzeroQFT", "NonGaussianQFT"):
        require(oid(output("base") + "/" + name) == base[name + "_tree"], name)
    # Only the files used in A need to agree. B later adds a library and a port.
    for rel in ["NonzeroQFT", "NonzeroQFT.lean", "lake-manifest.json", "lean-toolchain",
                *(f"vendor/{n}" for n in ("atlas", "bochner", "gaussian-field", "hilbert6", "osforgff", "rp-rotation"))]:
        require(oid(output("base", "a") + "/" + rel) == oid(output("base") + "/" + rel), rel)
    changed = git("diff", "--name-only", output("base", "b_and_marginal"), output("base")).decode().splitlines()
    require(changed == ["NONGAUSSIAN.md", "README.md", "SETUP.md"], "B source delta")
    require(oid(output("positive", "proof")) == pos["proof_output_tree"], "PositiveFourth first tree")
    for which in ("proof", "archive"):
        require(oid(output("positive", which) + "/PositiveFourth") == pos["PositiveFourth_tree"], which)
        require(oid(output("positive", which) + "/PositiveFourth.lean") == pos["PositiveFourth_blob"], which)
        require(oid(output("atlas", which) + "/AtlasTangent") == atlas["AtlasTangent_tree"], which)
    for key, step, names in [
        ("positive", "projection", ["comparator-a.json", "comparator-b.json", "comparator-marginal.json"]),
        ("positive", "recovery", ["recovery.txt"]),
        ("positive", "index", ["closure.json"]),
        ("atlas", "comparison", ["comparator-89.json", "comparator-13.json"]),
    ]:
        for path in names:
            rel = PREFIX[key] + "/work/verification/" + path
            require(oid(PIN[key][step] + ":" + rel) == oid(PIN[key]["record"] + ":" + rel), path)


def load_pinned():
    check_pins()
    packages = {}
    for key, paths in {
        "base": ["NonzeroQFT", "NonzeroQFT.lean", "NonGaussianQFT", "NonGaussianQFT.lean", "vendor"],
        "positive": ["PositiveFourth", "PositiveFourth.lean", "Verify.lean", "export-proof",
                     "comparator-a.json", "comparator-b.json", "comparator-marginal.json", "share.py", "check-module"],
        "atlas": ["AtlasTangent", "Verify.lean", "comparator-89.json", "comparator-13.json", "vendor/cqc", "check-module"],
    }.items():
        packages[key] = archive(output(key), *RULES, *paths)
    atlas_input = archive(PIN["atlas"]["archive"] + ":" + PREFIX["atlas"] + "/input",
                          "atlas/lean", "atlas.tree", "dependency.json", "license")
    ref = PIN["reference"]
    cqc = {n.removeprefix("vendor/cqc/"): v for n, v in packages["atlas"].items()
           if n.startswith("vendor/cqc/") and n not in {"vendor/cqc/check-source", "vendor/cqc/ORIGIN.md"}}
    cqc_ids = {}
    for line in cqc.pop("BLOB").decode().splitlines():
        revision, key, name = line.split()
        expected = ref["cqc"] if "/ScalingLimit/Foundation/" in name else ref["cqc_atlas"]
        require(revision == expected and key == verify.blob(cqc[name]), name)
        cqc_ids[name] = [revision, key]
    require(set(cqc_ids) == set(cqc) and len(cqc) == 12, "Atlas union")
    for name, key in CQC_REF.items():
        content = git("show", f"{ref['cqc']}:lean/{name}", repo=CQC)
        require(verify.blob(content) == key, name)
        cqc[name] = content
        cqc_ids[name] = [ref["cqc"], key]
    for name, (revision, key) in cqc_ids.items():
        require(oid(f"{revision}:lean/{name}", CQC) == key, name)
        if name in RULES or "/OsterwalderSchraderAxiom/" in name:
            require(oid(f"{ref['cqc']}:lean/{name}", CQC) == key, "Shared source " + name)
    rac, rac_ids = {}, {}
    for line in atlas_input["atlas.tree"].decode().splitlines():
        mode, kind, key, filename = line.split()
        if not filename.startswith("lean/"):
            continue
        name = filename.removeprefix("lean/")
        content = atlas_input["atlas/" + filename]
        require(mode == "100644" and kind == "blob" and
                verify.blob(content) == key == oid(f"{ref['atlas']}:{filename}", RAC), filename)
        rac[name] = content
        rac_ids[name] = [ref["atlas"], key]
    require(len(rac) == 6, "Atlas Lean file count")
    packages.update(cqc=cqc, rac=rac)
    return packages, atlas_input, {"cqc": cqc_ids, "atlas": rac_ids}


def lake_project(packages, inventory, files):
    expected = {(item["name"], item["revision"]): item for item in inventory["package"]}
    public = {name: row for (name, _), row in expected.items() if row["license"]}
    require(len(public) == 9, "mathlib closure")
    for (name, rev), row in expected.items():
        if name in public:
            continue
        repo = {"constructive_qft_comparator": CQC, "research_atlas_comparator": RAC}.get(name, REPO)
        require(oid(f"{rev}:{row['subdirectory']}", repo) == row["tree"], name)
    # Take exactly the existing public lock. Preserve each lean_lib's options, roots and globs.
    manifest = json.loads(packages["cqc"]["lake-manifest.json"])
    require(set(p["name"] for p in manifest["packages"]) == set(public), "external dependencies")
    config = packages["cqc"]["lakefile.toml"].decode().split("[[lean_lib]]")[0]
    config = config.replace('name = "constructive_qft_comparator"', 'name = "ising_non_gaussian"')
    config = config.replace('defaultTargets = ["ConstructiveQFT"]',
                            'defaultTargets = ["NonzeroQFT", "NonGaussianQFT", "PositiveFourth", "AtlasTangent"]')
    manifest["name"] = "ising_non_gaussian"
    layout = {"base": "base", "positive": "positive", "atlas": "atlas", "cqc": "reference/cqc", "rac": "reference/atlas"}
    for key, root in layout.items():
        src = packages[key]
        require(src["lean-toolchain"] == packages["cqc"]["lean-toolchain"], key)
        deps = json.loads(src["lake-manifest.json"])["packages"]
        require(set(public) <= {entry["name"] for entry in deps}, key)
        for entry in deps:
            if entry["type"] == "path":
                require(key == "atlas" and entry["dir"] == "vendor/cqc", "Unrecognized local package")
                continue
            item = expected[entry["name"], entry["rev"]]
            require(entry["url"] == item["repository"] and entry["subDir"] == item["subdirectory"], entry["name"])
        for block in src["lakefile.toml"].decode().split("[[lean_lib]]")[1:]:
            old = tomllib.loads(block)
            part = block.strip().splitlines()
            if "srcDir" in old:
                part.remove(f'srcDir = "{old["srcDir"]}"')
            directory = posixpath.join(root, old["srcDir"]) if "srcDir" in old else root
            part.insert(1, f'srcDir = "{directory}"')
            require(tomllib.loads("\n".join(part)) == dict(old, srcDir=directory), old["name"])
            config += "[[lean_lib]]\n" + "\n".join(part) + "\n\n"
    files["lakefile.toml"] = config.rstrip().encode() + b"\n"
    files["lean-toolchain"] = packages["cqc"]["lean-toolchain"]
    files["lake-manifest.json"] = verify.encode(manifest)


def add_sources(files, packages, ref_objects):
    changes = {}
    mapping = {key: {} for key in UNIT}
    for key, src in packages.items():
        for name, raw in src.items():
            dst = None
            data = raw
            if name in RULES or name.startswith("vendor/cqc/"):
                continue
            if key in ("cqc", "rac"):
                dst = ("reference/cqc/" if key == "cqc" else "reference/atlas/") + name
            elif name == "Verify.lean":
                dst = "check/" + key.capitalize() + ".lean"
            elif name == "export-proof":
                dst = name  # Runs from its own directory, now the common root.
            elif name.endswith(".lean") or key == "base" and name.startswith("vendor/"):
                dst = f"{key}/{name}"
            if dst is None:
                require(name in {"share.py", "check-module", *CONFIG.get(key, [])}, f"Unreviewed source {name}")
                continue
            if name in ("NonzeroQFT/SelectionScale.lean", "NonzeroQFT/SpectralWedgeDamping.lean"):
                # Hide private manuscript links without removing their titles or changing line numbers.
                data, count = re.subn(rb"\[([^]\n]+)\]\(https://github.com/[^)\n]+\)", rb"\1", raw)
                require(count == 1 and raw.find(b"/-!") < raw.index(b"https://") < raw.index(b"-/"), name)
                reason = "Remove a private link in an introductory comment, retaining its text."
            elif name.startswith("vendor/gaussian-field/") and name.endswith(".lean"):
                require(raw.startswith(b"module\n"), name)
                data = raw.replace(b"module\n", b"module -- Modified for Lean v4.37.0-rc1. See vendor/gaussian-field/ORIGIN.\n", 1)
                reason = "Make the existing port notice visible in this file as well."
            if data != raw:
                require(data.count(b"\n") == raw.count(b"\n") and
                        verify.code_only(raw).split() == verify.code_only(data).split(), dst)
                changes[dst] = {"original_sha256": verify.digest(raw), "original_blob": verify.blob(raw),
                                "prepared_sha256": verify.digest(data), "change": reason}
            require(dst not in files, dst)
            files[dst] = data
            if key in UNIT:
                mapping[key][name] = dst
    require(len(changes) == 11, "Comment edits")
    files["record/change.json"] = verify.encode(changes)
    for name, (rev, key) in ref_objects["cqc"].items():
        if name.endswith(".lean"):
            mapping["atlas"]["vendor/cqc/" + name] = "reference/cqc/" + name
    files["record/reference.json"] = verify.encode(ref_objects)
    files["record/pin.json"] = (HERE / "pin.json").read_bytes()
    return mapping


def add_license(files, input_files, inventory):
    toolchain = inventory["toolchain"]
    toolchain["repository"] = "https://github.com/leanprover/lean4"
    packages = [p for p in inventory["package"] if p["license"]]
    for rec in [toolchain, *packages]:
        for field in ("license", "notice"):
            if item := rec.get(field):
                name = item["path"]
                data = input_files[name]
                require(verify.digest(data) == item["sha256"], name)
                files[name] = data
    origins = json.loads((HERE / "origin.json").read_bytes())
    for row in inventory["vendor"]:
        key = row["name"]
        filename = f"base/vendor/{key}/LICENSE"
        require(files[filename] == input_files[row["license"]["path"]], key)
        origins[key]["license"] = {"path": filename, "sha256": row["license"]["sha256"]}
        if key == "osforgff":
            notice = "base/NonzeroQFT/SpectralYukawaLaplace.lean"
        else:
            notice = f"base/vendor/{key}/ORIGIN" + (".md" if key == "hilbert6" else "")
        require(origins[key]["revision"].encode() in files[notice], notice)
        origins[key]["adaptation"] = notice
    osref = origins["os-reconstruction"]
    osref["license"] = {"path": "license/apache-2.0.txt", "sha256": verify.digest(files["license/apache-2.0.txt"])}
    osref["adaptation"] = "reference/cqc/ConstructiveQFT/OsterwalderSchraderAxiom/ScalarField.lean"
    require(osref["revision"].encode() in files[osref["adaptation"]], "OS adaptation")
    files["record/dependency.json"] = verify.encode({
        "toolchain": toolchain, "package": packages, "port": origins,
        "checked_utc": "2026-12-12",
        "scope": "Public GitHub metadata and anonymous license bytes at each pin. See NOTICE.md for scope and exceptions.",
    })


def add_record(files, packages, mapping):
    # The base has narrative verification records. Relocate the one remaining source link.
    notes = {}
    for doc, index in [("STATE.md", "a"), ("NONGAUSSIAN.md", "b_and_marginal")]:
        raw = git("show", PIN["base"]["archive"] + ":" + PREFIX["base"] + "/work/" + doc)
        text = raw.decode().split("## 核验", 1)[1].split("\n## ", 1)[0].split("\n", 1)[1].strip()
        lines = [line for line in text.splitlines() if line and not line.startswith("Lean 已检查")]
        if index == "a":
            lines.append(next(line for line in text.splitlines() if line.startswith("Lean 已检查")).split("。[")[0] + "。")
        notes[index] = {"source": doc, "blob": verify.blob(raw), "original_sha256": verify.digest(raw),
                        "verified_commit": PIN["base"][index],
                        "extract": [s.replace("](../output/", "](../base/") for s in lines]}
    files["record/base.json"] = verify.encode(notes)
    for key, records in {
        "positive": ["build.txt", "lean.txt", "recovery.txt", "import.txt", "Import.lean",
                     "comparator-a.json", "comparator-b.json", "comparator-marginal.json", "closure.json"],
        "atlas": ["build.txt", "lean.txt", "time.txt", "comparator-89.json", "comparator-13.json"],
    }.items():
        prefix = PIN[key]["record"] + ":" + PREFIX[key] + "/work/verification"
        available = set(git("ls-tree", "--name-only", prefix).decode().splitlines())
        if key == "positive":
            records.extend(["check.json", "export.txt"])
            script = git("show", prefix + "/closure.py")
            require(verify.blob(script) == PIN["positive"]["index_script_blob"], "Export index script")
            files["check/closure.py"] = script.replace(b"parents[2]", b"parents[1]").replace(
                b'"output/export-proof"', b'"export-proof"')
        require(set(records) <= available, f"Incomplete {key} verification")
        for name, data in archive(prefix, *records, "source.sha256").items():
            dst = "check/Projection.lean" if name == "Import.lean" else f"record/{key}/{name}"
            files[dst] = data
        original = files[f"record/{key}/source.sha256"].decode().splitlines()
        expected = {name: checksum for checksum, name in (line.split("  ") for line in original)}
        require(len(expected) == len(original) == len(packages[key]), key)
        require(expected == {name: verify.digest(data) for name, data in packages[key].items()}, key)
        relevant = {name: mapping[key][name] for name in sorted(expected) if name in mapping[key]}
        omitted = sorted(set(expected) - set(relevant))
        require(omitted == sorted(RULES + CONFIG[key] + (["share.py", "check-module"] if key == "positive" else
                ["check-module", "vendor/cqc/BLOB", "vendor/cqc/ORIGIN.md", "vendor/cqc/check-source",
                 *("vendor/cqc/" + n for n in RULES)])), f"Unexpected exclusion in {key}")
        files[f"record/{key}/layout.json"] = verify.encode({"unchanged": relevant, "replaced_or_omitted": omitted})


def add_map(files):
    """Resolve the existing bilingual correspondence against the relocated Lean files only."""
    folder = PIN["article"] + ":" + DOC
    docs = archive(folder, "SOURCE.md", "inspect.lean", "inspect-strict.lean", "README.md")
    files["check/Base.lean"] = docs["inspect.lean"]
    files["check/Article.lean"] = docs["inspect-strict.lean"]
    statement = next(s for s in docs["README.md"].decode().splitlines() if s.startswith("All seven axiom reports"))
    files["record/article.json"] = verify.encode({
        "commit": PIN["article"], "map_blob": verify.blob(docs["SOURCE.md"]),
        "review_blob": verify.blob(docs["README.md"]), "axiom_summary": statement,
    })
    files["record/axiom.tsv"] = verify.axiom_index(files)
    cqc = "reference/cqc/" + CQC_MODEL
    roots = {
        "A": "base/NonzeroQFT", "B": "base/NonGaussianQFT", "P": "positive/PositiveFourth",
        "T": "base/vendor/atlas/Code/FrontierA", "R": "atlas/AtlasTangent", "D": cqc,
        "Q": "reference/atlas/ResearchAtlas/Atlas0013ThreeDimensionalIsingLimit",
        "L": cqc + "/ScalingLimit/Foundation", "O": "reference/cqc/ConstructiveQFT/OsterwalderSchraderAxiom",
    }
    require(verify.blob(docs["SOURCE.md"]) == PIN["article_map_blob"], "Article map revision")
    old = {"A": "nonzero-qft/output/", "B": "nonzero-qft/output/", "T": "nonzero-qft/output/",
           "P": "positive-fourth-lean/output/", "R": "atlas-tangent-lean/output/",
           "D": "atlas-tangent-lean/output/vendor/cqc/", "Q": "atlas-tangent-lean/input/atlas/lean/"}
    table = ["# Article index / 论文对应", "",
             "Numbering and declaration references from the bilingual manuscript at `" + PIN["article"] + "`.",
             "The first column gives the line in the original `SOURCE.md` (Git blob `" + PIN["article_map_blob"] +
             "`). The 419 links below work directly in this source tree, including links to the pinned definitions.",
             "第一列为原对应表行号。保留论文编号和模块代号，419 处引用分别指向本树中的 Lean 声明行。正文论证仍需独立审阅。",
             "", "[Scope and evidence / 核验范围](EVIDENCE.md) · [Recovery / 恢复](REPRODUCE.md)", "",
             "| Source line / 原表行 | Item / 编号 | Role / 作用 | Lean |", "| ---: | --- | --- | --- |"]
    count = 0
    for row, line in enumerate(docs["SOURCE.md"].decode().splitlines(), 1):
        if not line.startswith("| ") or " @" not in line:
            continue
        label, role, cell = [x.strip() for x in line.strip("|").split("|")]
        targets = []
        for item in cell.split("<br>"):
            mod = item.split("`")[1]
            name = roots[mod[0]] + mod[1:] + ".lean"
            refs = re.findall(r"`([^` ]+) @(\d+)`", item)
            require(refs and name in files, mod)
            if mod[0] in old:
                suffix = name.split("/", 2)[-1] if mod[0] in "DQ" else name.split("/", 1)[1]
                for _, num in refs:
                    require(f"(../../research/{old[mod[0]]}{suffix}#L{num})" in item, f"Original link in row {row}")
            targets.append(f"`{mod}` " + ", ".join(f"[`{decl} @{num}`]({name}#L{num})" for decl, num in refs))
            count += len(refs)
        table.append(f"| {row} | {label} | {role} | " + "<br>".join(targets) + " |")
    require(count == 419, "Incomplete article index")
    files["INDEX.md"] = ("\n".join(table) + "\n").encode()


def vet(files, inventory):
    private = (r"/(?:[Uu]sers|home|private|Volumes|opt/homebrew|var/folders|tmp)/|"
               r"(?:https?|git|ssh)://[^/\s]+@|git@github|(?:\.codex|\.ssh)/|"
               r"\b(?:gh[pousr]_[A-Za-z0-9]{20,}|github_pat_|sk-[A-Za-z0-9]{20,})|"
               r"(?:[a-f0-9]{8}-[a-f0-9]{4}-[a-f0-9]{4}-[a-f0-9]{4}-[a-f0-9]{12})|"
               r"-----BEGIN [A-Z ]*PRIVATE KEY-----")
    # Only the explicitly inventoried public GitHub repositories may appear in the preview.
    public = json.loads(files["record/dependency.json"])
    repositories = [public["toolchain"], *public["package"], *public["port"].values()]
    allowed = {p["repository"].removesuffix(".git").lower() for p in repositories}
    hosts = {p["repository"].split("/")[3].lower() for p in inventory["package"] if not p["license"]}
    for name, data in files.items():
        verify.valid_path(name)
        text = data.decode()
        require(not re.search(private, text, re.I) and not any(host in text.lower() for host in hosts),
                f"Local or non-public identifier in {name}")
        for url in re.findall(r"https?://github\.com/[\w.-]+/[\w.-]+", text, re.I):
            require(url.lower().removesuffix(".git") in allowed, f"Unlisted GitHub link in {name}")
        if "@" in text and not name.startswith("license/"):
            require(not re.search(r"[\w.-]@[\w.-]+\.\w+", text), f"Check address in {name}")
        require(not name.endswith((".tex", ".pdf", ".olean", ".ilean", ".ndjson", ".log", ".trace", ".pyc")),
                f"Unwanted payload {name}")


def prepare():
    packages, input_files, refs = load_pinned()
    inventory = json.loads(input_files["dependency.json"])
    files = {}
    lake_project(packages, inventory, files)
    mapping = add_sources(files, packages, refs)
    add_license(files, input_files, inventory)
    add_record(files, packages, mapping)
    add_map(files)
    files["check/Resolve.lean"] = (HERE / "template/Resolve.lean").read_bytes()
    graph, _ = verify.module_index(files)
    files["record/import.json"] = verify.encode(verify.import_record(graph))
    for name in [".gitignore", ".gitattributes", "verify.py", "README.md", "REPRODUCE.md", "EVIDENCE.md", "NOTICE.md"]:
        path = HERE / "template" / (name if name == "verify.py" else name + ".in")
        require(not path.is_symlink(), name)
        files[name] = path.read_bytes()
    vet(files, inventory)
    files["SHA256SUMS"] = verify.sums(files)
    verify.check(files)
    return files


def make_zip(files):
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_DEFLATED) as stream:
        for name in sorted(files):
            entry = zipfile.ZipInfo("ising-lean/" + name, (2026, 12, 12, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = (0o100755 if name == "export-proof" else 0o100644) << 16
            stream.writestr(entry, files[name], compress_type=zipfile.ZIP_DEFLATED, compresslevel=6)
    return buf.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", nargs="?", default="ising-lean", help="new basename under .preview")
    parser.add_argument("--zip", action="store_true", help="also write or check a local source zip")
    parser.add_argument("--check", action="store_true", help="compare an existing preview without overwriting it")
    args = parser.parse_args()
    require(re.fullmatch(r"[a-z0-9][a-z0-9_-]*", args.name), "Use a simple local preview name")
    parent = HERE / ".preview"
    tree = parent / args.name
    bundle = tree.with_suffix(".zip")
    require(not any(p.is_symlink() for p in (parent, tree, bundle)), "Refusing a link")
    if not args.check:
        require(not tree.exists() and not bundle.exists(), "Choose a new preview name or --check")
    files = prepare()
    if not args.check:
        parent.mkdir(mode=0o700, exist_ok=True)
        tree.mkdir(mode=0o700)
        for name, data in sorted(files.items()):
            dest = tree / name
            dest.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
            with dest.open("xb") as out:
                out.write(data)
            dest.chmod(0o700 if name == "export-proof" else 0o600)
    require(verify.read_tree(tree) == files, "Preview differs from the pinned sources")
    require(not (tree / ".git").exists() and not (tree / ".lake").exists(), "Keep this preview source-only")
    print(f"{tree.relative_to(HERE)}/SHA256SUMS  {verify.digest(files['SHA256SUMS'])}")
    if args.zip:
        if not args.check:
            with bundle.open("xb") as out:
                out.write(make_zip(files))
            bundle.chmod(0o600)
        with zipfile.ZipFile(bundle) as data:
            require(data.namelist() == ["ising-lean/" + p for p in sorted(files)], "Zip inventory")
            for name, raw in files.items():
                entry = data.getinfo("ising-lean/" + name)
                mode = 0o100755 if name == "export-proof" else 0o100644
                require(entry.external_attr >> 16 == mode and data.read(entry) == raw, f"Zip entry {name}")
        print(f"{bundle.relative_to(HERE)}  {sha256(bundle.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
