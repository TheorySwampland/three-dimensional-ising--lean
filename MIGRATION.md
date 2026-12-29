# Migration

On 2026-12-19 the research repositories moved from the GitHub organization `ACACIA0047` to [TheorySwampland](https://github.com/TheorySwampland). Names and commits are unchanged.

Files pinned by recorded hashes, patches and raw records in this repository keep the old addresses. For a repository that TheorySwampland now holds, read `https://github.com/ACACIA0047/<name>` in them as `https://github.com/TheorySwampland/<name>`.

## Link

Files whose SHA-256 or Git blob hash is recorded elsewhere keep their original bytes, so some of their relative links no longer open:

* Copies under `input/` keep the links of their originals. Read such a link from the folder of the original, which the `README.md` or the manifest of that input names.
* `lakefile.toml` and `lake-manifest.json` in `research/atlas-tangent-lean/output/` name this repository by its first address. Read `ACACIA0047/ising-3d-scaling-limit-lean` as `TheorySwampland/three-dimensional-ising--lean`.
* Relative links that leave this repository lead to other repositories in the same workspace. Read `<path>/Topic/<name>/`, `<path>/Lean/<name>/` or `<path>/<name>/` as `https://github.com/TheorySwampland/<name>`, if that repository is public.

## Constructive QFT

On 2026-12-29 the private repository `ACACIA0047/constructive-qft-comparator` became `ACACIA0047/constructive-qft--comparator`. In the research workspace, read `Lean/constructive-qft-comparator` as `constructive-qft--comparator` at the workspace root.

The frozen inputs, source digests, original setup scripts and recorded dependency versions keep the former address. The Lake package name remains `constructive_qft_comparator`.

* In `research/ising-i-lean/output/` or `research/unique-cft-lean/output/`, run `uv run --offline --no-project python -B ../../../script/prepare.py --source-only` to prepare local package overrides from the new location. The wrapper supplies the new root to the recorded setup script. Omit `--source-only` to copy available build caches.
* For the historical source checks of Ising I, the unique limit and the stress tensor, use commit `c6da02e40742bf55def4a6d39717a13060d5077b` of the statement repository. Reproduce relative paths in the original manifests in an isolated checkout. The former `ScaleAndConformalCovariance/Challenge.lean` cited by the unique limit is available at `86c37d4bbe2adeb91b4643b18e1caff113115bd5`.
* The `positive-fourth-lean` project keeps its recorded `nonzero_qft` dependency. For a local Lake override, use `nonzero_qft` at `d683008e` and the statement repository's `lean/` directory at `3cb1ac6f`.
