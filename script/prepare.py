"""Run the frozen Ising I or Unique CFT setup against the relocated statement package."""
from pathlib import Path
import runpy
import sys
import tempfile


def main() -> None:
    project = Path.cwd().resolve()
    repository = Path(__file__).resolve().parents[1]
    if project not in {repository / "research" / unit / "output"
                       for unit in ("ising-i-lean", "unique-cft-lean")}:
        sys.exit("Run from research/ising-i-lean/output or research/unique-cft-lean/output.")
    source = repository.parents[1] / "constructive-qft--comparator"
    if not (source / "lakefile.toml").is_file():
        sys.exit(f"Missing statement package at {source}")
    # The two setup files and their source manifests are pinned. Only supply the new root.
    setup = runpy.run_path(str(project / "setup"))
    package = "constructive_qft_comparator"
    setup["SOURCES"][package] = source
    local = setup["LOCAL"] / package
    if local.is_dir():
        for link in local.iterdir():
            if not link.is_symlink() or link.exists():
                continue
            target = source / link.name
            if target.exists():
                with tempfile.TemporaryDirectory(dir=local) as temp:
                    replacement = Path(temp) / link.name
                    replacement.symlink_to(target, target_is_directory=target.is_dir())
                    replacement.replace(link)
    setup["main"]()


if __name__ == "__main__":
    main()
