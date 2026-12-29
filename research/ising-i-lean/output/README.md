# Ising I

The main theorems concern the zero-field nearest-neighbour Ising model on $\mathbb Z^3$ at the critical coupling, with the infinite-volume free state. The field is $z(a)a^3\sum_x\sigma_x f(ax)$ for a positive deterministic function $z$. No regularity, scaling exponent or distinguished test is required of $z$.

## Theorem

The public namespace is `IsingI`. [FieldLimit and NonGaussianLimit](IsingI/Definition.lean) keep the lattice spacings, multiplier, limit law and Wightman family as parameters.

| Result | Declaration | Quantifier |
| --- | --- | --- |
| A₁ | [`exists_nonzero_qft_limit`](IsingI/Existence.lean) | One choice of units and spacings gives a nonzero field. The variant ending in `_for` fixes the free state first. |
| A₁′ | [`exists_nonzero_qft_limit_all_tests`](IsingI/CommonUnits.lean) | Choose the law and mesh before choosing a probe. Each probe yields that law in new units and the same change in every Wightman degree. |
| A₂ | [`every_subsequential_limit_is_qft`](IsingI/Universal.lean) | Every nonzero weak limit in the given units has convergent mixed moments on the original sequence and a nonzero Wightman reconstruction. |
| B₁ | [`exists_non_gaussian_qft_limit`](IsingI/NonGaussian.lean) | The same witnesses can realize both fourth-order conclusions. The argument is independent of SM1. |
| B₁′ | [`exists_non_gaussian_qft_limit_all_tests`](IsingI/CommonUnits.lean) | The same common mesh and field retain both fourth-order witnesses in every probe unit. |
| B₂ | [`every_subsequential_limit_is_non_gaussian_qft`](IsingI/Every.lean) | Every such weak limit has both fourth-order witnesses. [`FieldLimit.toNonGaussian`](IsingI/Every.lean) retains any given reconstruction. |
| SM1 | [`square_bubble`](IsingI/Bubble.lean) | $B_R\asymp\chi_R^2/R^3$ at every integer $R\ge 1$. |
| SM2 | [`four_point_comparison`](IsingI/StatisticalMechanics.lean) | A single lower constant works for every four sites. [The upper bound is attained for repeated sites](IsingI/Shape.lean). |
| SM3 | [`fourth_cumulant_gap`](IsingI/Gap.lean) | Every fixed quartet of nonzero nonnegative real Schwartz tests has a dimensionless gap at all sufficiently small positive real spacings. |

The OS family uses `E2.InteriorPositiveTime`, `E4.Schwartz` and `OriginalGrowth`. [Reconstruction](IsingI/Existence.lean) is at the level of Wightman distributions in two space dimensions. The positive reflected pairing excludes a zero two-point distribution. [Separated](IsingI/Separated.lean) gives a strictly negative connected moment at order four on disjoint compact positive-time supports. The [four-point argument](IsingI/WickFour.lean) uses ordered tests to exclude Wick factorization. [Uniqueness](IsingI/Uniqueness.lean) fixes the limiting field law. The proof does not identify the laws obtained along different sequences.

For a fixed mesh, the [change-of-units lemmas](IsingI/CommonUnits.lean) identify the multiplier as $c=\|\Phi(p)\|_2^{-1}$. The limiting field becomes $c\Phi$, each distribution $W_n$ becomes $c^n W_n$, and both fourth-order differences are multiplied by $c^4$. [UnitEquivalence](IsingI/UnitEquivalence.lean) proves the implications in both directions between the general and variance-normalized statements. This does not compare different meshes.

## Proof guide

* [Units](IsingI/Units.lean) proves $z(a_j)Z_{a_j}(p)\to\|\Phi(p)\|_2>0$ for every nonzero nonnegative test. [Mesh](IsingI/Mesh.lean) uses reciprocal integers to prove properties of the same law. [UniversalOS](IsingI/UniversalOS.lean) and [Rescale](IsingI/Rescale.lean) supply the axioms and their change of units.
* [PositiveCurrent](IsingI/PositiveCurrent.lean), [Magnetic](IsingI/Magnetic.lean) and [Wall](IsingI/Wall.lean) give the wired one-arm estimate. [WireBound](IsingI/WireBound.lean) treats finite domains with holes. [Ordinary](IsingI/Ordinary.lean) and [Wire](IsingI/Wire.lean) compare current hits with finite-field limits. [The contradiction](IsingI/BoxHit/Contradiction.lean) combines the marked estimates, prefix tails, record radii and tent correction.
* [FourPoint](IsingI/FourPoint.lean) keeps the four endpoint labels fixed. [SM2](IsingI/Shape.lean) compares arbitrary shapes. Independently, [the raw deficit](IsingI/Window/Deficit.lean) and [the four standard deviations](IsingI/Window/Bound.lean) give SM3. [Transfer](IsingI/Window/Transfer.lean) multiplies by $z(a)^4$ and passes to the original sequence. It also excludes every Gaussian marginal at each admissible test.

## Build

Use a checkout of the complete Ising solution repository. This directory is `research/ising-i-lean/output`. Keep `osterwalder-schrader-reconstruction--lean` next to this repository under `Lean/` and `constructive-qft--comparator` next to `Lean/` in the parent directory. These two inputs are local paths. The [manifest](lake-manifest.json) fixes the transitive dependencies, including mathlib and GaussianField. The [toolchain](lean-toolchain) is Lean 4.37.0-rc1.

The [source digest list](source.sha256) records the proof modules, reference files, local reconstruction inputs and build configuration used here. To use `shasum -a 256 -c -s source.sha256` with the historical paths, see the [migration record](../../../MIGRATION.md#constructive-qft). The digest list does not replace a published commit or a kernel check.

The [Lake file](lakefile.toml) builds the lattice proofs directly from the earlier units in this checkout. The archived `ConstructiveQFT` definitions have their own module tree. The current comparator supplies `QFTInfra` and `QFTModel`. Only GaussianField supplies `Nuclear` and `SchwartzNuclear`.

For an offline build with the toolchain installed, put GaussianField at the OS project's `.lake/packages/GaussianField` and set `MATHLIB_DIR` to the cached mathlib checkout including its own packages. The default is `$HOME/.local/share/lean/mathlib/v4.37.0-rc1`. Run from this directory.

```sh
export LEAN_NUM_THREADS=3
uv run --offline --no-project python -B ../../../script/prepare.py
lake --no-cache --rehash build IsingI
lake --no-cache env lean -j1 -DwarningAsError=true Verify.lean
./recheck
```

The [preparation script](../../../script/prepare.py) runs the [frozen setup](setup) with the relocated package and creates project-local package overrides and independent copies of available build caches. Pass `--source-only` in a fresh build directory to skip copying the three external packages' build caches. Mathlib and its dependencies use the shared checkout in both modes. [`Verify.lean`](Verify.lean) rejects imports of the reference or any challenge module, checks the stated theorems for unapproved axioms, and prints the principal types. [`recheck`](recheck) exports the general theorems and their dependencies for replay by the Lean kernel.

## Verification record

* The [dependency check](../work/verification/axioms.log) covered 53 theorems. Its 13,090 imported modules contained no challenge or reference module. The permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
* The [kernel replay](../work/verification/kernel.log) accepted the export of 24 named results and their proof dependencies. These include all six general or common-mesh statements, the three lattice estimates and four equivalences of normalization conventions.
* The [comparator report](../work/verification/comparator.json) accepted the 16 declarations listed below, with the default Lean kernel on macOS, outside a Linux sandbox. It checks the variance-normalized reference statements. No general-normalization challenge was added to the reference repository.

## Comparator

[Reference](Reference.lean) imports five current comparator modules without declaring a local challenge. [Solution](IsingI/Solution.lean) and [Auxiliary](IsingI/Auxiliary.lean) give the matching declarations. The four QFT proofs use A₂ and B₂ for prescribed variance limits. Compactness and the change of test select a common sequence for the two existence claims. The [configuration](comparator.json) names four variance-normalized QFT claims, eight supporting field results and four statistical-mechanics results. It excludes full scaling-limit uniqueness and covariance. The arbitrary-$z$ results are checked separately by `Verify.lean` and `recheck`.

```sh
lake build Reference
lake comparator --config comparator.json --json
```

The standard comparator requires Linux with bubblewrap. The local macOS invocation for trusted source checkouts adds `--inadvisably-no-sandbox`. The report records that distinction. Inspect the statement comparison, axiom check, kernel report and final judgement separately.
