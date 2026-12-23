# Migration

On 2026-12-19 the research repositories moved from the GitHub organization `ACACIA0047` to [TheorySwampland](https://github.com/TheorySwampland). Names and commits are unchanged.

Files pinned by recorded hashes, patches and raw records in this repository keep the old addresses. For a repository that TheorySwampland now holds, read `https://github.com/ACACIA0047/<name>` in them as `https://github.com/TheorySwampland/<name>`.

## Link

Files whose SHA-256 or Git blob hash is recorded elsewhere keep their original bytes, so some of their relative links no longer open:

* Copies under `input/` keep the links of their originals. Read such a link from the folder of the original, which the `README.md` or the manifest of that input names.
* `lakefile.toml` and `lake-manifest.json` in `research/atlas-tangent-lean/output/` name this repository by its first address. Read `ACACIA0047/ising-3d-scaling-limit-lean` as `TheorySwampland/three-dimensional-ising--lean`.
* Relative links that leave this repository lead to other repositories in the same workspace. Read `<path>/Topic/<name>/`, `<path>/Lean/<name>/` or `<path>/<name>/` as `https://github.com/TheorySwampland/<name>`, if that repository is public.
