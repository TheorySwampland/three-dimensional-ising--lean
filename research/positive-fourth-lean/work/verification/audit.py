"""Read-only consistency checks for the handoff. This does not replay Lean proofs."""
from hashlib import sha1, sha256
from pathlib import Path
import json
import re

record = Path(__file__).resolve().parent
unit = record.parents[1]
source = unit / "output"
material = unit / "input"


def check(ok, context):
    if not ok:
        raise SystemExit(f"Mismatch in {context}")


def read_json(path):
    return json.loads(path.read_text())


def check_file(path, expected):
    check(sha256(path.read_bytes()).hexdigest() == expected, path)


def verify_input():
    for line in (material / "paper.tree").read_text().splitlines():
        entry, name = line.split("\t")
        data = (material / "paper" / name).read_bytes()
        git_blob = f"blob {len(data)}\0".encode() + data
        check(sha1(git_blob).hexdigest() == entry.split()[2], name)
    deps = read_json(material / "dependency.json")
    pins = {p["name"]: p for p in read_json(source / "lake-manifest.json")["packages"]}
    check(set(pins) == {p["package"] for p in deps["package"]}, "dependency list")
    for p in deps["package"]:
        pin = pins[p["package"]]
        check((pin["url"], pin["rev"], pin["subDir"]) ==
              (p["repository"], p["revision"], p["subdirectory"]), p["package"])
    for p in deps["package"] + deps["vendor"]:
        if notice := p["license"]:
            check_file(material / notice["file"], notice["sha256"])


def verify_source():
    paths = set()
    for line in (record / "source.sha256").read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        check_file(source / name, digest)
        paths.add(name)
    files = [source / "PositiveFourth.lean", *sorted((source / "PositiveFourth").glob("*.lean"))]
    check(all(str(p.relative_to(source)) in paths for p in files), "Lean source coverage")
    lines = sum(len(p.read_bytes().splitlines()) for p in files)
    print(f"Proof and projection: {len(files)} modules, {lines} lines")
    text = (record / "lean.txt").read_text()
    check(not re.search(r"error|warning|failed|panic|sorryAx", text, re.I), "Lean transcript")
    found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", text)
    expected = re.findall(r"^#print axioms (\S+)$", (source / "Verify.lean").read_text(), re.M)
    check([prefix + name for name in expected] == [name for name, _ in found], "axiom coverage")
    for name, deps in found:
        check({s.strip() for s in deps.split(",")} == axioms, name)
    print(f"Recorded axiom lists: {len(found)}, all standard")
    check("No Challenge or auxiliary statement imported." in
          (record / "import.txt").read_text(), "import inspection")


def verify_export():
    table = read_json(record / "closure.json")
    log = (record / "export.txt").read_text()
    check(table["sha256"] in log, "export digest")
    check(set(table["axioms"]) == axioms and table["counts"]["axiom"] == 3,
          "axioms in the export")
    roots = re.findall(r'"\$ns\.([^"]+)"', (source / "export-proof").read_text())
    check([prefix + name for name in roots] == table["roots"], "export root list")
    replayed = (record / "recovery.txt").read_text()
    check("The output of Verify.lean matches lean.txt byte for byte." in replayed,
          "relocated archive")
    print(f"Recorded export: {len(roots)} roots, {table['sha256']}")


def verify_result(name):
    result = read_json(record / name)
    report = result["report"]
    check(result["judgement"] == "accepted", name)
    if name.startswith("comparator-"):
        cfg = read_json(source / name)
        check(all(report["config"][k] == v for k, v in cfg.items()), name)
        check(set(cfg["permitted_axioms"]) == axioms, name)
        for step in ["compare_statements", "build_challenge", "build_solution",
                     "export_challenge", "export_solution"]:
            check(report[step]["judgement"] == "success", f"{name} {step}")
    check(report["check_axioms"]["judgement"] == "success", name)
    kernels = report["kernel_reports"]
    if name == "check.json":
        wanted = {"Lean default", "Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"}
        check(set(kernels) == wanted, name)
        text = report["check_axioms"]["output"]["str"]["string"]
        check({x.strip() for x in text.split(":", 1)[1].split(",")} == axioms, name)
    else:
        check("Lean default" in kernels, name)
    check(all(run["judgement"] == "success" for run in kernels.values()), name)
    print(f"{name} accepted · {', '.join(kernels)} · sandboxed={result['sandboxed']}")


prefix = "ConstructiveQFT.Model.Ising3D.ScalingLimit."
axioms = {"propext", "Quot.sound", "Classical.choice"}
if __name__ == "__main__":
    verify_input()
    verify_source()
    verify_export()
    for filename in ["comparator-a.json", "comparator-b.json", "comparator-marginal.json", "check.json"]:
        verify_result(filename)
