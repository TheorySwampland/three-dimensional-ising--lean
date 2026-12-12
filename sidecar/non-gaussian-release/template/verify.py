"""Offline integrity and evidence checks for the Ising source distribution. Python 3.11+."""
from collections import Counter
from hashlib import sha1, sha256
from pathlib import Path, PurePosixPath
import json
import posixpath
import re
import tomllib
import zipfile

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NS = "ConstructiveQFT.Model.Ising3D.ScalingLimit."
R13 = "ResearchAtlas.Atlas0013ThreeDimensionalIsingLimit."
R89 = "ResearchAtlas.Atlas0089IsingSubsequentialQftExistence."
TARGET = {
    "a": ("NonzeroQFT.Challenge", NS + "Challenge", NS + "exists_nonzero_qft_limit"),
    "b": ("NonGaussianQFT.Challenge", NS + "Challenge", NS + "exists_non_gaussian_qft_limit"),
    "marginal": ("NonGaussianQFT.Challenge", NS + "Auxiliary.NonGaussianity",
                 NS + "Auxiliary.NonGaussianity.exists_nonGaussian_tangent"),
    "89": ("AtlasTangent.Main", R89 + "Challenge", R89 + "exists_variance_normalized_subsequential_limit"),
    "13": ("AtlasTangent.VarianceNonGaussian", R13 + "VarianceNonGaussian.Challenge",
           R13 + "VarianceNonGaussian.exists_variance_normalized_non_gaussian_subsequential_limit"),
}
PROJECTION = "PositiveFourth.Projection"
REFERENCE = {r for _, r, _ in TARGET.values()}
ROOTS = ["NonzeroQFT.Challenge", "NonGaussianQFT.Challenge", "PositiveFourth", PROJECTION,
         "AtlasTangent.VarianceNonGaussian", "AtlasTangent.Main"]
DECL = re.compile(r"\b(?:theorem|lemma|def|structure|abbrev|inductive|class)\s+([^ (:\[{]+)")
NAME = re.compile(r"[A-Za-z0-9_./-]+")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def blob(data):
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def original_tree(files, changes, directory):
    """Git SHA-1 tree of these regular 100644 files, using pre-edit blob IDs for annotated comments."""
    entries = {}
    for path, data in files.items():
        if path.startswith(directory + "/"):
            node = entries
            *parts, name = path[len(directory)+1:].split("/")
            for part in parts:
                node = node.setdefault(part, {})
            node[name] = changes[path]["original_blob"] if path in changes else blob(data)

    def hash_dir(node):
        parts = {}
        for name, value in node.items():
            if isinstance(value, dict):
                parts[name + "/"] = b"40000 " + name.encode() + b"\0" + hash_dir(value)
            else:
                parts[name] = b"100644 " + name.encode() + b"\0" + bytes.fromhex(value)
        data = b"".join(parts[k] for k in sorted(parts))
        return sha1(b"tree %d\0" % len(data) + data).digest()

    return hash_dir(entries).hex()


def encode(data):
    return (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()


def valid_path(name):
    require(NAME.fullmatch(name) and not name.startswith("/") and
            all(s not in {"", ".", "..", ".git", ".lake", "__pycache__"} for s in name.split("/")),
            f"Unexpected path {name}")


def sums(files):
    return "".join(f"{digest(files[n])}  {n}\n" for n in sorted(files) if n != "SHA256SUMS").encode()


def read_tree(root):
    result = {}
    # No traversal of dependency checkouts after building, nor of Git metadata.
    for p in root.iterdir():
        if p.name in {".git", ".lake"}:
            continue
        for f in [p, *(p.rglob("*") if p.is_dir() and not p.is_symlink() else ())]:
            name = f.relative_to(root).as_posix()
            valid_path(name)
            require(not f.is_symlink(), f"Unexpected link {name}")
            if not f.is_dir():
                require(f.is_file(), f"Unexpected entry {name}")
                result[name] = f.read_bytes()
    return result


def code_only(data):
    """Mask comments and strings to avoid matching words in prose. For these sources only."""
    src = data.decode()
    depth = start = 0
    pieces = []
    for item in re.finditer(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"', src):
        tok = item[0]
        if not depth:
            if tok == "-/":
                continue
            pieces.append(src[start:item.start()])
        if tok == "/-":
            depth += 1
        elif tok == "-/":
            depth -= 1
        if not depth:
            pieces.append(" ")
            start = item.end()
    require(not depth, "Unclosed block comment")
    return "".join(pieces) + src[start:]



def module_index(files):
    """Read explicit imports in this particular set of Lean headers, including import all."""
    graph, locations = {}, {}
    for name, data in sorted(files.items()):
        if not name.endswith(".lean") or name.startswith("check/"):
            continue
        parts = PurePosixPath(name).with_suffix("").parts
        skip = 3 if name.startswith("base/vendor/") else 2 if parts[0] == "reference" else 1
        mod = ".".join(parts[skip:])
        require(mod not in graph, f"Duplicate Lean module {mod}")
        locations[mod] = name
        edges = []
        code = code_only(data)
        for line in code.splitlines():
            if re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s", line):
                item = re.fullmatch(r"\s*(?:(?:public|private|meta)\s+)*import (?:all )?([\w.]+)\s*", line)
                require(item, f"Review import syntax in {name}")
                edges.append(item[1])
        require(edges, f"No imports in {name}")
        graph[mod] = sorted(edges)
        if mod not in REFERENCE:
            require(not re.search(r"\b(?:sorry|admit|sorryAx|native_decide)\b|^\s*axiom\s", code, re.M),
                    f"Review proof in {name}")
        else:
            require(name.startswith("reference/") and "  sorry" in data.decode(), name)
    return graph, locations


def closure(graph, root):
    seen, mathlib = set(), set()
    todo = [root]
    while todo:
        mod = todo.pop()
        if mod.split(".")[0] == "Mathlib":
            mathlib.add(mod)
        elif mod not in seen:
            require(mod in graph, f"Unresolved import {mod} from {root}")
            seen.add(mod)
            todo.extend(graph[mod])
    return seen, mathlib


def import_record(graph):
    """Boundary stops at explicit Mathlib imports, not at a theorem's kernel dependencies."""
    require(len(graph) == 846, f"Unexpected module count {len(graph)}")
    out = {}
    for root in ROOTS + sorted(REFERENCE):
        local, external = closure(graph, root)
        refs = local & REFERENCE
        require(refs == ({root} if root in REFERENCE else set()), f"Reference leak in {root}")
        if root in REFERENCE:
            require(all(x.startswith(("ConstructiveQFT.", "ResearchAtlas.")) for x in local),
                    f"Solution leak in {root}")
        elif root not in ROOTS[:2]:
            require(not (set(ROOTS[:2]) & local), f"Base solution alias in {root}")
        if root != PROJECTION:
            require(PROJECTION not in local, f"Projection leak in {root}")
        if root.startswith("AtlasTangent."):
            require({x for x in local if x.startswith("ResearchAtlas.")} == {R13 + "Definition"}, root)
        if root == "AtlasTangent.Main":
            require("AtlasTangent.VarianceNonGaussian" in local, root)
        out[root] = {
            "local_modules_including_root": len(local),
            "by_namespace": dict(sorted(Counter(x.split(".")[0] for x in local).items())),
            "reference_modules": sorted(x for x in local if x.startswith(("ResearchAtlas.", "ConstructiveQFT."))),
            "distinct_mathlib_imports": len(external),
            "module_list_sha256": digest(("\n".join(sorted(local)) + "\n").encode()),
        }
    for mod in graph:
        if mod not in REFERENCE:
            require(not REFERENCE.intersection(graph[mod]), f"Unexpected reference import in {mod}")
        for child in graph[mod]:
            require(child in graph or child.split(".")[0] == "Mathlib", f"Missing {child}")
    return out


def axiom_index(files):
    rows = ["scope\tbasis\tdeclaration\taxioms"]
    for name, prefix, count in [("Base", NS, 7), ("Article", "Article.", 1)]:
        commands = re.findall(r"^#print axioms (\S+)", files[f"check/{name}.lean"].decode(), re.M)
        require(len(commands) == count, name)
        for short in commands:
            rows.append(f"{name}\treview summary\t{prefix}{short}\tpropext, Classical.choice, Quot.sound")
    for name in ("positive", "atlas"):
        log = files[f"record/{name}/lean.txt"].decode()
        for full, listing in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", log):
            rows.append(f"{name}\tLean transcript\t{full}\t{' '.join(listing.split())}")
    return ("\n".join(rows) + "\n").encode()


def check_axioms(files, unit, count):
    script = files["check/" + unit.capitalize() + ".lean"].decode()
    log = files[f"record/{unit}/lean.txt"].decode()
    requested = re.findall(r"^#print axioms (\S+)", script, re.M)
    entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    require(len(dict(entries)) == len(entries) == len(requested) == count, f"{unit} axiom count")
    for short, (full, deps) in zip(requested, entries):
        require(full == short or full.endswith("." + short), f"Unexpected declaration {full}")
        require({part.strip() for part in deps.split(",")} == STANDARD, f"Unexpected axiom for {full}")
    require("sorryAx" not in log and "error:" not in log, unit)
    return set(dict(entries))


def signature(data, full):
    """Compare the named binder/type text at these declarations, with whitespace normalized."""
    text = code_only(data)
    found = []
    for m in re.finditer(r"^theorem (\S+)", text, re.M):
        if not full.endswith("." + m[1]):
            continue
        scopes = []
        for cmd, name in re.findall(r"^(namespace|end) ([\w.]+)\s*$", text[:m.start()], re.M):
            if cmd == "namespace":
                scopes.append(name)
            elif scopes and scopes[-1] == name:
                scopes.pop()
        if ".".join(scopes + [m[1]]) == full:
            found.append(" ".join(text[m.end():].split(":= by", 1)[0].split()))
    require(len(found) == 1, f"Expected one signature for {full}")
    return found[0]


def accepted(data, kernels, config=None):
    report = data["report"]
    require(data["judgement"] == "accepted" and data["sandboxed"] is False, "Unexpected judgement or mode")
    stages = ["check_axioms"]
    if config is not None:
        require(report["config"] == dict(config, definition_names=None), "Recorded configuration mismatch")
        stages += ["resolve_dependencies", "build_challenge", "build_solution", "export_challenge",
                   "export_solution", "compare_statements"]
    for stage in stages:
        require(report[stage]["judgement"] == "success", f"Failed {stage}")
    require(set(report["kernel_reports"]) == kernels, "Kernel list")
    for kernel in kernels:
        require(report["kernel_reports"][kernel]["judgement"] == "success", kernel)


def evidence(files, locations, imports, pins):
    review = json.loads(files["record/article.json"])
    require(review["commit"] == pins["article"] and review["map_blob"] == pins["article_map_blob"] and
            all(a in review["axiom_summary"] for a in STANDARD),
            "Article axiom summary")
    require(files["record/axiom.tsv"] == axiom_index(files), "Axiom inventory")
    notes = json.loads(files["record/base.json"])
    for key, row in notes.items():
        require(pins["base"][key] == row["verified_commit"], key)
        require("默认" in "".join(row["extract"]), f"Incomplete base excerpt for {key}")
    require(pins["base"]["joint_export_sha256"] in str(notes["b_and_marginal"]["extract"]), "Base export")
    pos = check_axioms(files, "positive", 25)
    atlas = check_axioms(files, "atlas", 34)
    for group, ids in (("base", ["a", "b", "marginal"]), ("positive", ["a", "b", "marginal"]),
                       ("atlas", ["89", "13"])):
        for key in ids:
            solution, reference, theorem = TARGET[key]
            if group == "positive":
                solution = PROJECTION
            label = "comparator.json" if group == "base" and key == "a" else f"comparator-{key}.json"
            cfg = json.loads(files[f"config/{group}/{label}"])
            require(cfg["solution_module"] == solution and cfg["challenge_module"] == reference and
                    cfg["theorem_names"] == [theorem] and set(cfg["permitted_axioms"]) == STANDARD,
                    f"Wrong {group} target {key}")
            require(signature(files[locations[solution]], theorem) ==
                    signature(files[locations[reference]], theorem), f"Changed statement {theorem}")
            if group != "base":
                require(theorem in (pos if group == "positive" else atlas), theorem)
                accepted(json.loads(files[f"record/{group}/{label}"]), {"Lean default"}, cfg)
    for root, name, mark in [
        (PROJECTION, "positive/import.txt", "No Challenge or auxiliary statement imported."),
        ("AtlasTangent.Main", "atlas/lean.txt", "No Challenge in the solution imports."),
    ]:
        data = files["record/" + name].decode()
        values = dict(re.findall(r"^(\w+) modules = (\d+)$", data, re.M))
        require(len(values) == (4 if root == PROJECTION else 10) and mark in data, name)
        for prefix, count in values.items():
            require(imports[root]["by_namespace"][prefix] == int(count), f"Import count {prefix}")
        require(all(mod in data.splitlines() for mod in imports[root]["reference_modules"]), name)
    index = json.loads(files["record/positive/closure.json"])
    original_script = files["check/closure.py"].replace(b"parents[1]", b"parents[2]").replace(
        b'"export-proof"', b'"output/export-proof"')
    require(blob(original_script) == pins["positive"]["index_script_blob"], "Export index script")
    targets = [NS + x for x in re.findall(r'"\$ns\.([^"]+)"', files["export-proof"].decode())]
    require(index["roots"] == targets and len(set(targets)) == 7 and set(targets) <= pos, "Export targets")
    require(set(index["axioms"]) == STANDARD and index["counts"]["axiom"] == 3, "Export axioms")
    require(index["sha256"] == pins["positive"]["joint_export_sha256"] and
            index["meta"]["lean"]["githash"] == json.loads(files["record/dependency.json"])["toolchain"]["commit"],
            "Export version")
    log = files["record/positive/export.txt"].decode()
    require(index["sha256"] in log and f"{index['lines']} {index['bytes']}" in log, "Export log")
    inputs = set(index["checked_dependencies"])
    require(len(inputs) == 6 and inputs - pos == {NS + "boxExpectation_le_sum_pair"} and
            b"theorem boxExpectation_le_sum_pair " in files["base/NonzeroQFT/CurrentStep.lean"], "Export inputs")
    raw = files["record/positive/check.json"]
    require(digest(raw) == pins["positive"]["replay_report_sha256"], "Replay report digest")
    replay = json.loads(raw)
    accepted(replay, {"Lean default", "Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"})
    for stage in ("build_report", "resolve_dependencies"):
        require(replay["report"][stage]["judgement"] == "skipped", "Expected direct replay mode")
    require(replay["report"]["check_axioms"]["output"]["str"]["string"] ==
            "Uses axioms: propext, Classical.choice, Quot.sound", "Reported replay axioms")
    for unit, count in [("positive", 25), ("atlas", 34)]:
        layout = json.loads(files[f"record/{unit}/layout.json"])
        old = files[f"record/{unit}/source.sha256"].decode().splitlines()
        table = dict(line.split("  ")[::-1] for line in old)
        require(len(table) == count and set(table) == set(layout["unchanged"]) | set(layout["replaced_or_omitted"]),
                unit + " source coverage")
        for original, new in layout["unchanged"].items():
            require(digest(files[new]) == table[original], f"Changed {new}")


def dependencies(files, locations):
    cfg = tomllib.loads(files["lakefile.toml"].decode())
    manifest = json.loads(files["lake-manifest.json"])
    inv = json.loads(files["record/dependency.json"])
    require(cfg["name"] == manifest["name"] == "ising_non_gaussian", "Lake package")
    require(cfg["defaultTargets"] == ["NonzeroQFT", "NonGaussianQFT", "PositiveFourth", "AtlasTangent"],
            "Default targets")
    pins = {item["name"]: item for item in inv["package"]}
    require(len(pins) == len(manifest["packages"]) == 9 and
            {p["name"] for p in manifest["packages"]} == set(pins), "Public lock")
    for p in manifest["packages"]:
        expected = pins[p["name"]]
        require(p["type"] == "git" and p["url"] == expected["repository"] and
                p["rev"] == expected["revision"] and p["subDir"] == expected["subdirectory"] and
                re.fullmatch(r"https://github\.com/(?:leanprover|leanprover-community)/[\w.-]+", p["url"]),
                f"Unexpected dependency {p['name']}")
    require(cfg["require"] == [{"name": "mathlib", "git": pins["mathlib"]["repository"],
                                 "rev": pins["mathlib"]["revision"]}], "Direct dependencies")
    require(files["lean-toolchain"].decode().strip() == inv["toolchain"]["name"], "Lean pin")
    require(len(cfg["lean_lib"]) == 10, "Library count")
    for mod, name in locations.items():
        options = [lib for lib in cfg["lean_lib"] if mod.split(".")[0] in lib.get("roots", [lib["name"]])]
        # Hilbert6.Spectral has a multi-part root.
        if mod.startswith("Hilbert6.Spectral."):
            options = [lib for lib in cfg["lean_lib"] if lib["name"] == "Hilbert6Spectral"]
        require(len(options) == 1 and name == options[0]["srcDir"] + "/" + mod.replace(".", "/") + ".lean",
                "Unresolved module " + mod)
    require(len(inv["port"]) == 8, "Port inventory")
    for item in [inv["toolchain"], *pins.values(), *inv["port"].values()]:
        for field in ("license", "notice"):
            if item.get(field):
                notice = item[field]
                require(digest(files[notice["path"]]) == notice["sha256"], notice["path"])
        if "adaptation" in item:
            require(item["revision"].encode() in files[item["adaptation"]], item["adaptation"])
    rp = inv["port"]["rp-rotation"]
    require(digest(files[rp["license"]["path"]] + b"\n") == rp["upstream_sha256"], "CC BY end of file")
    changes = json.loads(files["record/change.json"])
    for name, change in changes.items():
        require(change["prepared_sha256"] == digest(files[name]), name)
    pins = json.loads(files["record/pin.json"])
    for project, folder in [("base", "NonzeroQFT"), ("base", "NonGaussianQFT"), ("base", "vendor"),
                            ("positive", "PositiveFourth"), ("atlas", "AtlasTangent")]:
        tag = pins[project]
        path = f"{project}/{folder}"
        require(original_tree(files, changes, path) == tag[folder + "_tree"], path)
        if folder + "_blob" in tag:
            require(blob(files[path + ".lean"]) == tag[folder + "_blob"], path + ".lean")
    refs = json.loads(files["record/reference.json"])
    for group, count in [("atlas", 6), ("cqc", 14)]:
        require(len(refs[group]) == count, group)
        for name, (rev, key) in refs[group].items():
            origin = group
            if group == "cqc" and not name.startswith("ConstructiveQFT/Model/Ising3D/ScalingLimit/"):
                origin = "cqc_atlas"
            require(rev == pins["reference"][origin], f"Source revision {name}")
            if name.endswith(".lean"):
                path = f"reference/{group}/{name}"
                require(blob(files[path]) == key, path)


def links(files):
    resolved = anchors = 0
    for name, data in files.items():
        if not name.endswith(".md") and name != "record/base.json":
            continue
        for label, target in re.findall(r"\[([^]\n]+)\]\(([^)\n]+)\)", data.decode()):
            if target.startswith(("https://", "http://")):
                continue
            link, _, anchor = target.partition("#")
            path = posixpath.normpath(posixpath.join(posixpath.dirname(name), link))
            valid_path(path)
            require(path in files or any(n.startswith(path + "/") for n in files), f"Broken link {name} → {target}")
            if anchor:
                require(re.fullmatch("L[1-9][0-9]*", anchor), f"Non-line anchor {target}")
                n = int(anchor[1:])
                lines = files[path].decode().splitlines()
                require(n <= len(lines), target)
                if name == "INDEX.md":
                    match = DECL.search(lines[n-1])
                    require(match and label == f"`{match[1]} @{n}`", f"Stale declaration {target}")
                    anchors += 1
            resolved += 1
    require(anchors == 419, f"Article mapping count {anchors}")
    return resolved, anchors


def review(files, path):
    """Optional comparison with the separately distributed anonymous review zip, without extracting it."""
    pins = json.loads(files["record/pin.json"])
    require(digest(path.read_bytes()) == pins["review_zip_sha256"], "Unexpected article review archive")
    prefix = "non-gaussian-limit/"
    with zipfile.ZipFile(path) as archive:
        inventory = archive.read(prefix + "SHA256SUMS").decode().splitlines()
        require(len(inventory) == len(archive.namelist()) - 1 == 49, "Review inventory size")
        for line in inventory:
            h, name = line.split("  ")
            require(digest(archive.read(prefix + name)) == h, f"Review digest {name}")
        require(archive.read(prefix + "inspect.lean") == files["check/Base.lean"] and
                archive.read(prefix + "inspect-strict.lean") == files["check/Article.lean"], "Inspection scripts")
        original = archive.read(prefix + "SOURCE.md")
    require(blob(original) == pins["article_map_blob"], "Wrong article source map")
    rows = []
    for number, line in enumerate(original.decode().splitlines(), 1):
        if line.startswith("| ") and " @" in line:
            rows.append((str(number), *line.split("|")[1:3], re.findall(r"`([^`]+)`", line.split("|")[3])))
    relocated = []
    for line in files["INDEX.md"].decode().splitlines():
        if line.startswith("| ") and "#L" in line:
            cells = line.split("|")
            relocated.append((cells[1].strip(), *cells[2:4], re.findall(r"`([^`]+)`", cells[4])))
    require(rows == relocated and len(rows) == 110, "Article items, module names or declaration lines differ")
    print("Anonymous review zip verified. All 110 index rows agree with the original source map.")


def check(files):
    require(files["SHA256SUMS"] == sums(files), "Changed, missing or unexpected file")
    require(len(files) == len({n.casefold() for n in files}), "Case collision")
    for name, data in files.items():
        valid_path(name)
        require(data and b"\x00" not in data, name)
        data.decode()
    graph, locations = module_index(files)
    imports = import_record(graph)
    require(json.loads(files["record/import.json"]) == imports, "Import inventory")
    dependencies(files, locations)
    evidence(files, locations, imports, json.loads(files["record/pin.json"]))
    link_count, refs = links(files)
    print(f"{len(files)-1} digests, {len(graph)} library modules, {link_count} relative links, {refs} article references")
    print("Eight configurations, five Comparator reports, one six-checker replay report and 25 + 34 recorded axiom lists checked.")
    print("No Lean compilation, kernel execution or network access.")
    return graph, locations


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--imports", metavar="MODULE", help="list a local module closure and its mathlib boundary")
    parser.add_argument("--review", type=Path, metavar="ZIP", help="also check the original anonymous review archive")
    args = parser.parse_args()
    files = read_tree(Path(__file__).resolve().parent)
    graph, paths = check(files)
    if args.review:
        review(files, args.review)
    if args.imports:
        local, external = closure(graph, args.imports)
        for mod in sorted(local):
            print(mod, paths[mod])
        for mod in sorted(external):
            print(mod, "(external)")
