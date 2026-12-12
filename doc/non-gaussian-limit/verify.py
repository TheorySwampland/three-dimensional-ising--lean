"""Check the bilingual editions and resolve the declaration references in SOURCE.md."""

import argparse
import collections
import functools
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PAPERS = ("paper-zh", "paper-en", "significance-zh", "significance-en")
BAD_LOG = re.compile(
    r"^!|^Overfull|Missing character:|undefined references|Reference .+ undefined|"
    r"Citation .+ undefined|multiply defined|Rerun to get cross-references right", re.M
)
DISPLAY = re.compile(r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?)\}(.*?)\\end\{\1\}", re.S)
DECLARATION = re.compile(r"\b(?:theorem|lemma|def|structure|abbrev|inductive|class)\s+([^ (:\[{]+)")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(path):
    return path.read_text(encoding="utf-8")


def formulas(body):
    for env, formula in DISPLAY.findall(body):
        # A translation can add or remove text adjacent to a symbol.
        math = re.sub(r"\\text\{[^{}]*\}", "", formula)
        yield env, re.sub(r"\s+", "", math).rstrip(".,，。")


def keys(body):
    return collections.Counter(re.findall(r"\\(?:eqref|ref|label|cite(?:\[[^]]+\])?)\{([^}]+)\}", body))


def edition(lang):
    main = read(ROOT / f"paper-{lang}.tex")
    names = re.findall(r"\\input\{" + lang + r"/([^}]+)\}", main)
    chapters = {name: read(ROOT / lang / f"{name}.tex") for name in names}
    require(len(chapters) == len(names) > 0, f"Invalid chapter list in {lang}")
    body = main + "\n" + "\n".join(chapters.values())
    labels = re.findall(r"\\label\{([^}]+)\}", body)
    aux = read(ROOT / ".aux" / f"paper-{lang}.aux")
    numbers = dict(re.findall(r"^\\newlabel\{([^}]+)\}\{\{([^}]+)\}", aux, re.M))
    require(len(labels) == len(set(labels)) and all(k in numbers for k in labels),
            f"Duplicate or unresolved label in {lang}")
    cited = set(x for item in re.findall(r"\\cite(?:\[[^]]+\])?\{([^}]+)\}", body)
                for x in item.split(","))
    bibliography = re.findall(r"\\bibitem\{([^}]+)\}", read(ROOT / "reference.tex"))
    require(cited == set(bibliography) and len(cited) == len(bibliography),
            f"Bibliography mismatch in {lang}: {cited ^ set(bibliography)}")
    return chapters, {key: numbers[key] for key in labels}


def check_coverage(chapters, labels):
    table = read(ROOT / "SOURCE.md")
    entries = {
        key.strip()
        for cell in re.findall(r"^\| ([^|]+) \|", table, re.M)
        for key in cell.split(",")
    }
    prefixes = {"lemma": "Lem.", "definition": "Def.", "theorem": "Thm.", "figure": "Fig."}
    covered = 0
    for body in chapters.values():
        env = "section"
        for line in body.splitlines():
            match = re.match(r"\s*\\begin\{([^}]+)\}", line)
            if match:
                env = match[1]
            for key in re.findall(r"\\label\{([^}]+)\}", line):
                n = labels[key]
                if key.startswith("sec:"):
                    require(f"## § {n}　" in table, f"Unmapped section {n}")
                else:
                    ident = f"{prefixes[env]} {n}" if env in prefixes else f"({n})"
                    require(ident in entries, f"Unmapped {key} ({ident})")
                covered += 1
    require(covered == len(labels), "Incomplete source map")


def check_edition():
    en, en_labels = edition("en")
    zh, zh_labels = edition("zh")
    require(list(en) == list(zh) and en_labels == zh_labels, "Different chapters or numbering")
    check_coverage(en, en_labels)
    count = 0
    for name, english in en.items():
        chinese = zh[name]
        require(keys(english) == keys(chinese), f"Check citations and labels in {name}")
        math = list(formulas(english))
        require(math == list(formulas(chinese)), f"Check displayed mathematics in {name}")
        count += len(math)
    print(f"{len(en)} chapters, {len(en_labels)} matching labels, {count} matching math displays")
    for name in PAPERS:
        log = read(ROOT / ".aux" / f"{name}.log")
        require(not BAD_LOG.search(log), f"Review the log for {name}")
        pdf = ROOT / "output" / "pdf" / f"{name}.pdf"
        require(pdf.read_bytes() == (ROOT / ".aux" / f"{name}.pdf").read_bytes(),
                f"Stale PDF for {name}")
        info = subprocess.check_output(["pdfinfo", pdf], text=True)
        pages = int(re.search(r"^Pages:\s+(\d+)", info, re.M)[1])
        require(pages == 1 if name.startswith("significance") else pages > 1, f"Page count for {name}")
        require(not re.search(r"^Author:.*\S", info, re.M), f"Author field present in {name}")
        text = subprocess.check_output(["pdftotext", "-enc", "UTF-8", pdf, "-"], text=True)
        require("??" not in text and "\ufffd" not in text, f"Check extracted text in {name}")
        pages_text = text.rstrip("\f").split("\f")
        require(len(pages_text) == pages and all(page.strip() for page in pages_text),
                f"Blank or unreadable page in {name}")
        links = subprocess.check_output(["pdfinfo", "-url", pdf], text=True)
        require("file:/" not in links, f"Local link in {name}")
        fonts = subprocess.check_output(["pdffonts", pdf], text=True).splitlines()
        require(len(fonts) > 2 and all(line.split()[-5] == "yes" for line in fonts[2:]),
                f"Unembedded font in {name}")
        print(f"{name}: {pages} page(s)")


def check_map(base, extra, comparator, atlas):
    c = comparator / "lean" / "ConstructiveQFT"
    roots = {
        "A": base / "NonzeroQFT", "B": base / "NonGaussianQFT",
        "T": base / "vendor" / "atlas" / "Code" / "FrontierA",
        "P": extra / "PositiveFourth",
        "R": atlas / "output/AtlasTangent",
        "D": atlas / "output/vendor/cqc/ConstructiveQFT/Model/Ising3D",
        "Q": atlas / "input/atlas/lean/ResearchAtlas/Atlas0013ThreeDimensionalIsingLimit",
        "L": c / "Model" / "Ising3D" / "ScalingLimit" / "Foundation",
        "O": c / "OsterwalderSchraderAxiom",
    }

    @functools.lru_cache(None)
    def lines(path):
        return read(path).splitlines()

    count = 0
    for line in read(ROOT / "SOURCE.md").splitlines():
        if not line.startswith("| ") or " @" not in line:
            continue
        for item in line.split("|")[-2].strip().split("<br>"):
            module = item.split(chr(96))[1]
            src = roots[module[0]].joinpath(*module.split("/")[1:]).with_suffix(".lean")
            refs = re.findall(r"\x60([^\x60 ]+) @(\d+)\x60", item)
            require(refs, f"Missing anchor in {item}")
            for decl, n in refs:
                match = DECLARATION.search(lines(src)[int(n) - 1])
                require(match and match[1] == decl, f"Check {module}:{n} for {decl}")
                if module[0] not in "LO":
                    if module[0] in "RDQ":
                        folder, branch = atlas, "atlas-tangent-lean"
                    elif module[0] == "P":
                        folder, branch = extra, "positive-fourth-lean/output"
                    else:
                        folder, branch = base, "nonzero-qft/output"
                    suffix = src.relative_to(folder)
                    link = f"(../../research/{branch}/{suffix.as_posix()}#L{n})"
                    require(link in item, f"Broken source link for {decl}")
                count += 1
    require(count > 0, "Empty source map")
    print(f"{count} declaration references resolved on the supplied sources")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex-only", action="store_true", help="skip Lean source lookup")
    parser.add_argument("--base", type=Path, default=ROOT / "../../research/nonzero-qft/output")
    parser.add_argument("--extra", type=Path, default=ROOT / "../../research/positive-fourth-lean/output")
    parser.add_argument("--atlas", type=Path, default=ROOT / "../../research/atlas-tangent-lean")
    parser.add_argument("--comparator", type=Path, help="comparator checkout containing lean/")
    args = parser.parse_args()
    check_edition()
    if not args.tex_only:
        comparator = args.comparator or args.base / ".lake" / "packages" / "constructive_qft_comparator"
        check_map(args.base, args.extra, comparator, args.atlas)
