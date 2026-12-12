# Verification scope

[Exact signature](../../output/PositiveFourth.lean) · [Lemma map](../../output/PROOF.md) · [Reproduction](../../output/SETUP.md) · [中文记录](../STATE.md)

## Source identity

| Item | Identifier |
| --- | --- |
| Proof modules and original-name projections | `90bf29fe63ea8bdc8c07896cf9082d7ee2d4be45` |
| Standalone output snapshot, including the final signature inspection | `10e9b05e0d2055c50a832fdab11590143ddf61ec` |
| Git tree of `research/positive-fourth-lean/output` at that commit | `4a4647ee3e49592c411b8560aef9786cf21c5266` |
| Shared A/B project | `d683008e423d964a39887f5196f3e331b97a923c` |
| Original problem and foundation | `3cb1ac6f220125060ea5463d13f57245c1469758` |
| Lean 4.37.0-rc1 | `0b77e12952ad39077d80d8bd6b66d601f225c321` |
| mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

All 15 proof and projection modules are identical between the proof commit and the output snapshot. [Source hashes](source.sha256) cover them, the separate type check, three Comparator configurations, the toolchain, the Lake files and the development and export helpers. [The first build](build.txt) and [the relocated archive](recovery.txt) used the same pinned A/B, problem and mathlib caches. Only the 15 new modules were compiled in the relocated package. Read [the original inputs](../../input/README.md) for the scope of the manuscript and [the upstream assessment](../../input/UPSTREAM.md) for the licenses.

## What each check establishes

* [Verify.lean](../../output/Verify.lean) checks a direct type with real Schwartz maps, reciprocal radii and integrals, and prints types and axiom dependencies. [The transcript](lean.txt) includes the fixed-law theorem and the all-probe theorem. [Import.lean](Import.lean) inspects the actual transitive module names of the projection. [The result](import.txt) includes only foundation and OS modules from the problem package.
* The [A](comparator-a.json), [B](comparator-b.json) and [non-Gaussian marginal](comparator-marginal.json) reports compare the original named statements to corollaries of the new proof. They include untouched build messages from the separate problem side. Only that side loads the reference statement modules with holes. No registered statement in this version specifies the stronger universal test quantifier.
* The [proof export](../../output/export-proof) names seven roots in `PositiveFourth`, independently of the three projections. [The index](closure.json) lists the roots and six checked dependencies. Its counts are for the joint transitive closure. Both opaque records have a value and `isUnsafe = false`. They are `String.Internal.append` and `Lean.opaqueId`. The only axiom records are `propext`, `Classical.choice` and `Quot.sound`.
* [The replay report](check.json) concerns precisely the exported proof file identified in [the export log](export.txt). A replay from an export does not authenticate the originating source directory. The archive, source hash check, build and fresh export address that separate step. All reports use the local macOS settings with Lake's Linux sandbox disabled.

## Read-only check

Run from the research unit root. The first command checks record consistency, including the manuscript Git object IDs, the lockfile and license digests. It does not launch Lean. The second command optionally rebuilds the declaration index from an existing NDJSON file.

```sh
uv run --no-project work/verification/audit.py
uv run --no-project work/verification/closure.py <export.ndjson>
```

The 793,714,374-byte export is reproducible and is outside version control. The original run used `output/.lake/recovery-10e9b05/.lake/positive-fourth.ndjson` relative to this unit.
