# /// script
# requires-python = ">=3.11"
# ///
"""Check the source snapshot, pinned statements, notices and recorded verification."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib

UNIT = Path(__file__).resolve().parents[1]
INPUT = UNIT / "input"
OUT = UNIT / "output"
RESULT = UNIT / "work/verification"
RAC = "72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def require(test, message):
    if not test:
        raise SystemExit(message)


def read_json(path):
    return json.loads(path.read_text())


def check_input():
    tree = (INPUT / "atlas.tree").read_text().splitlines()
    require(len(tree) == 17, "Incomplete Atlas snapshot")
    for line in tree:
        _, kind, expected, relative = line.split()
        content = (INPUT / "atlas" / relative).read_bytes()
        digest = hashlib.sha1(b"blob %d\0" % len(content) + content).hexdigest()
        require(kind == "blob" and expected == digest, f"Wrong Atlas file {relative}")
    subprocess.run([OUT / "vendor/cqc/check-source"], check=True)
    inventory = read_json(INPUT / "dependency.json")
    tooling = inventory["toolchain"]
    require(tooling["name"] == (OUT / "lean-toolchain").read_text().strip(), "Wrong Lean version")
    require((OUT / "lean-toolchain").read_bytes() ==
            (INPUT / "atlas/lean/lean-toolchain").read_bytes(), "Atlas Lean version mismatch")
    for record in [tooling, *inventory["package"], *inventory["vendor"]]:
        for field in ("license", "notice"):
            if notice := record.get(field):
                path = INPUT / notice["path"]
                require(hashlib.sha256(path.read_bytes()).hexdigest() == notice["sha256"],
                        f"Wrong notice {path}")
    pins = {(p["name"], p["revision"]) for p in inventory["package"]}
    packages = {p["name"]: p for p in read_json(OUT / "lake-manifest.json")["packages"]}
    require(packages["research_atlas_comparator"]["rev"] == RAC, "Unexpected Atlas revision")
    original = read_json(INPUT / "atlas/lean/lake-manifest.json")["packages"]
    for p in [*packages.values(), *original]:
        if p["type"] == "git":
            require((p["name"], p["rev"]) in pins, f"Unknown pin for {p['name']}")
    for p in original:
        if p["name"] != "constructive_qft_comparator":
            require(packages[p["name"]]["rev"] == p["rev"], f"Changed dependency {p['name']}")
    sources = list((OUT / "AtlasTangent").glob("*.lean"))
    for path in sources:
        require(not re.search(r"\b(sorry|admit|axiom|sorryAx)\b|^.*import .*\.Challenge\b",
                              path.read_text(), flags=re.M), f"Review {path}")
    print(f"{len(tree)} Atlas files, {len(pins)} package versions and notices checked.")
    print(f"{len(sources)} solution modules, {sum(len(p.read_text().splitlines()) for p in sources)} lines.")


def check_problem(number, registered_name, results):
    config = read_json(OUT / f"comparator-{number}.json")
    status = next((INPUT / "atlas/problem").glob(f"{number:04d}-*/status.toml"))
    record = next(item for item in tomllib.loads(status.read_text())["statement"]
                  if item["name"] == registered_name)
    module = config["challenge_module"]
    original = (INPUT / "atlas/lean" / (module.replace(".", "/") + ".lean")).read_text()
    solution = (OUT / (config["solution_module"].replace(".", "/") + ".lean")).read_text()
    head = f'theorem {record["declaration"]} :'
    namespace = module.removesuffix(".Challenge")
    full = namespace + "." + record["declaration"]
    require(config["theorem_names"] == [full] and set(config["permitted_axioms"]) == AXIOMS,
            f"Comparator configuration mismatch for {number}")
    for text in [original, solution]:
        require(f"namespace {namespace}\n" in text and text.count(head) == 1, f"Missing {full}")
    require(original.split(head)[1].split(":= by")[0] == solution.split(head)[1].split(":= by")[0],
            f"Different stated type for {full}")
    print(f"#{number} {registered_name} has the original name and type.")
    if not results:
        return
    data = read_json(RESULT / f"comparator-{number}.json")
    report = data["report"]
    require(data["judgement"] == "accepted", f"Unaccepted report for {number}")
    require(not report["config"].get("definition_names"), "Unexpected definition holes")
    for key, value in config.items():
        require(report["config"][key] == value, f"Wrong {key} for {number}")
    for key in ("resolve_dependencies", "build_challenge", "build_solution",
                "export_challenge", "export_solution", "compare_statements", "check_axioms"):
        require(report[key]["judgement"] == "success", f"{key} failed for {number}")
    require(report["kernel_reports"]["Lean default"]["judgement"] == "success",
            f"Kernel failure for {number}")
    log = (RESULT / "lean.txt").read_text()
    require("No Challenge in the solution imports." in log and "error:" not in log and
            "error(" not in log and "sorryAx" not in log, "Read the Lean verification log")
    matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    requested = re.findall(r"^#print axioms ([^\s]+)", (OUT / "Verify.lean").read_text(), re.M)
    require(len(dict(matches)) == len(matches) == len(requested), "Incomplete axiom audit")
    for decl in requested:
        require(any(k == decl or k.endswith("." + decl) for k, _ in matches),
                f"Axiom report does not cover {decl}")
    require(full in dict(matches), f"No axiom list for {full}")
    for name, axioms in matches:
        require({ax.strip() for ax in axioms.split(",")} == AXIOMS, f"Review axioms for {name}")
    print(f"#{number} accepted, Lean default, {len(matches)} axiom lists checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", action="store_true", help="Check the two recorded Comparator reports too")
    args = parser.parse_args()
    check_input()
    if args.results:
        checked = set()
        for line in (RESULT / "source.sha256").read_text().splitlines():
            digest, name = line.split("  ", 1)
            require(hashlib.sha256((OUT / name).read_bytes()).hexdigest() == digest,
                    f"Source file changed since verification: {name}")
            checked.add(name)
        require(all(p.relative_to(OUT).as_posix() in checked
                    for p in (OUT / "AtlasTangent").glob("*.lean")), "Unrecorded solution module")
        print(f"{len(checked)} project files match their verification hashes.")
    check_problem(89, "Main", args.results)
    check_problem(13, "VarianceNonGaussian", args.results)
