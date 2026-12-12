"""Package just the anonymous review material and an internal SHA-256 manifest."""

import hashlib
import io
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parent
CHAPTERS = (
    "intro model base fourth inverse fold energy record field cone angle "
    "detection strict gaussian verification"
).split()
ENTRY = ("paper-en", "paper-zh", "significance-en", "significance-zh")
FILES = (
    "README.md", "SOURCE.md", "build.sh", "verify.py", "bundle.py",
    "inspect.lean", "inspect-strict.lean", "style.tex", "reference.tex",
    "figure/slab.tex", "figure/disk.tex",
    *(f"{name}.tex" for name in ENTRY),
    *(f"{lang}/{name}.tex" for lang in ("en", "zh") for name in CHAPTERS),
    *(f"output/pdf/{name}.pdf" for name in ENTRY),
)


def assemble():
    stream = io.BytesIO()
    data = {name: (ROOT / name).read_bytes() for name in sorted(FILES)}
    hashes = [f"{hashlib.sha256(content).hexdigest()}  {name}\n" for name, content in data.items()]
    data["SHA256SUMS"] = "".join(hashes).encode("ascii")
    with zipfile.ZipFile(stream, "w") as archive:
        for name, content in data.items():
            item = zipfile.ZipInfo("non-gaussian-limit/" + name, (2026, 12, 12, 0, 0, 0))
            item.create_system = 3
            item.external_attr = (0o100755 if name == "build.sh" else 0o100644) << 16
            archive.writestr(item, content, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(stream) as archive:
        for name, content in data.items():
            if archive.read("non-gaussian-limit/" + name) != content:
                raise ValueError(name)
    return stream.getvalue()


if __name__ == "__main__":
    payload = assemble()
    (ROOT / "output" / "review.zip").write_bytes(payload)
    print(f"{hashlib.sha256(payload).hexdigest()}  output/review.zip")
