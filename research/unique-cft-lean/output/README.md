# The unique critical Ising field

[The target](UniqueCFT/Model/Interface.lean) asks for a full lattice limit in unit two-point normalization, its non-Gaussian reconstruction and conformal covariance, and the classification of every nonzero weak limit in arbitrary positive units. [Model.UniqueLimit](UniqueCFT/Model/UniqueLimit.lean) proves the full statement for every critical state. [Comparator.Unique](UniqueCFT/Comparator/Unique.lean) puts the conclusion in the challenge namespace. See the [proof guide](../work/PROOF.md) and [verification status](../work/STATE.md) for the precise scope of the checks. The pure-power amplitude is a separate problem.

## Proof guide

Start with [UniqueCFT.lean](UniqueCFT.lean) for the integrated library or select one of the following imports.

| Import under `UniqueCFT` | Result | Input |
| --- | --- | --- |
| [Model.UniqueLimit](UniqueCFT/Model/UniqueLimit.lean) | Existence, uniqueness, normalization and classification in the original statement | Critical state |
| [Model.Report.Spatial.ActualRelative](UniqueCFT/Model/Report/Spatial/ActualRelative.lean) | Sphere pairing and the relative skew estimate on the physical chart | Unique stationary posterior at the chart |
| [Analysis.Rigidity.Chain.TariffLocal](UniqueCFT/Analysis/Rigidity/Chain/TariffLocal.lean) | Arbitrarily accurate local primitives in finite dimension | Analytic residual with a relative skew estimate |
| [Selection.ChartFinal](UniqueCFT/Selection/ChartFinal.lean) | Control of the analytic chart | Relative pairing on the finite center |
| [Model.Reconstruction](UniqueCFT/Model/Reconstruction.lean) | Non-Gaussian reconstruction on the prescribed law | Nonzero weak lattice limit |
| [Limit.Classification](UniqueCFT/Limit/Classification.lean) | Positive multiplier and normalization ratios for every other nonzero limit | Full nonzero weak limit, reconstruction and scaling law |
| [Limit.TwoMesh.Fixed](UniqueCFT/Limit/TwoMesh/Fixed.lean) | Full convergence | Dyadic convergence and fixedness at three |
| [Model.OrbitReading](UniqueCFT/Model/OrbitReading.lean) | Compact connected set of limits and scalar criteria for uniqueness | Critical state, one probe |
| [Lattice.BubbleFinal](UniqueCFT/Lattice/BubbleFinal.lean) | Strict two-sided powers for ratios across scales | Critical state |
| [Lattice.TwoPoint.Full](UniqueCFT/Lattice/TwoPoint/Full.lean) | Strict dimension interval for any scale-covariant tangent | One such tangent |
| [Model.SpinExponent](UniqueCFT/Model/SpinExponent.lean) | Unique logarithmic spin slope across all directions and probes | A single variance-ratio exponent |
| [Lattice.PlaneEntropy](UniqueCFT/Lattice/PlaneEntropy.lean) | Translation invariance, submodularity and a one-site entropy bound | Critical state |
| [Lattice.PlanePure](UniqueCFT/Lattice/PlanePure.lean) | Purity of the compatible plane state | Critical state |
| [Lattice.SweepIsing](UniqueCFT/Lattice/SweepIsing.lean) | Disk entropy, contact identity and limiting perimeter slope | Critical state |
| [Model.Balance](UniqueCFT/Model/Balance.lean) | A magnetic tangent with ordered mean contact and strip readings | Critical state, fixed probe and positive smoothing parameter |
| [Model.Existence](UniqueCFT/Model/Existence.lean) | A non-Gaussian conformal quantum field tangent with dimension strictly between one half and three quarters | Any critical state and normalization probe |
| [Model.AngularPlane](UniqueCFT/Model/AngularPlane.lean) | A common angular profile, reserve and polygon estimates | Any critical state |
| [Model.AngularLimit](UniqueCFT/Model/AngularLimit.lean) | Full convergence from a calibrated angular comparison | Local rigidity and transfer of the loop readings for that profile |
| [Model.AngularEndpoint](UniqueCFT/Model/AngularEndpoint.lean) | Fixedness and comparison on a single physical angular table | Any critical state and normalization probe |
| [Model.Report.Split](UniqueCFT/Model/Report/Split.lean) | A common physical neighborhood with the compact linear splitting | Stable magnetic tangents and an interior probe |
| [Model.Report.Spatial.Neighborhood](UniqueCFT/Model/Report/Spatial/Neighborhood.lean) | An invariant analytic chart and a unique stationary posterior for large odd blocks | Stable magnetic tangents and an invariant interior test |
| [Analysis.Rigidity.Approx.Artin](UniqueCFT/Analysis/Rigidity/Approx/Artin.lean) | Approximation to arbitrary prescribed order by convergent complex power series | A finite analytic system and a centered formal solution |
| [Analysis.Rigidity.Gradient.Descent](UniqueCFT/Analysis/Rigidity/Gradient/Descent.lean) | Local gradient inequality | Real analytic germ vanishing at the origin in finite dimension |
| [Analysis.Rigidity.Curve.Existence](UniqueCFT/Analysis/Rigidity/Curve/Existence.lean) | Real analytic curve selection | Finitely many local analytic sign constraints |
| [Model.PlaneRigidity](UniqueCFT/Model/PlaneRigidity.lean) | The full conclusion for a critical state | Marked balance on the finite arcs and local control of the analytic germ |
| [Model.NetStrip](UniqueCFT/Model/NetStrip.lean) | Equality and vanishing terminal loss on the selected sequence | Rectangle and disk comparisons on one common extraction, vacuum and planar covariance |
| [Model.Equality](UniqueCFT/Model/Equality.lean) | A scale-covariant tangent before proving uniqueness | Potential estimates and two fixed scales on equality states |
| [Model.Loop](UniqueCFT/Model/Loop.lean) | Full convergence from a comparison of two loop readings | Potential estimates, fixedness, local rigidity and endpoint comparison |
| [Model.Local](UniqueCFT/Model/Local.lean) | Ward reduction to one open patch for each higher even order | Actual scale-covariant tangent |
| [Model.Observation](UniqueCFT/Model/Observation.lean) | Conformal covariance via the characteristic functional | Finite observation estimates for a scale-covariant tangent |
| [Conformal.ObservationBoundReduction](UniqueCFT/Conformal/ObservationBoundReduction.lean) | Screening and reduction to single-patch path estimates | Actual scaling tangent with its kernel, path bounds for the final implication |
| [Model.Reduction](UniqueCFT/Model/Reduction.lean) | Equivalence to uniqueness plus one Ward tangent | Critical state, one probe |

### Layer order

The [layer check](layer) reports direct dependencies and rejects backwards imports. Files within a layer import the smallest useful predecessor. The order makes it possible to replace the lattice realization or a convergence argument without importing the downstream classification.

1. `Analysis` holds estimates and identities used in more than one setting.
2. `Entropy`, `Field` and `Geometry` hold the matrix and set inequalities, field and kernel operations, and geometric calculations.
3. `Limit`, `Observation` and `Selection` handle changes of mesh and unit, finite observation estimates, and convergence of trajectories.
4. `Lattice` supplies the model-specific bounds and limiting arguments on critical Ising laws.
5. `Conformal` handles the special conformal maps, Ward identities, and the transfer of estimates to separated kernels.
6. `Model` combines the branches for the target. It keeps hypotheses in theorem statements until an earlier layer provides them.
7. `Comparator` exports precisely the proved challenge statements. The library root does not import these adapters.

## Build

Use Lean through elan with the [pinned toolchain](lean-toolchain). The local layout uses [Ising I](../../ising-i-lean/output/README.md), QFT Comparator, OS reconstruction with its GaussianField checkout, and the matching mathlib checkout under `~/.local/share/lean/mathlib/`. Set `MATHLIB_DIR` to override that last path. The [input checksums](../input/comparator.sha256) are relative to the comparator repository.

```sh
./setup
./layer
LEAN_NUM_THREADS=2 lake --no-cache build +UniqueCFT +UniqueCFT.Comparator
./check Verify.lean -DwarningAsError=true
```

[Setup](setup) stages source links and copies available build caches into the project-local `.lake` directory. Run `./setup --source-only` in a fresh directory to omit the optional cache copies. A collaborator editing a single module can run `./check UniqueCFT/Model/Interface.lean -DwarningAsError=true`. This checks one file against existing imports. Lake tracks changed dependencies. Run `lake --no-cache build UniqueCFT` to include independent branches outside the root imports.

[Verify.lean](Verify.lean) rejects reference and challenge imports, local axioms, and theorem dependencies beyond `propext`, `Classical.choice` and `Quot.sound` throughout the imported project modules. It also checks that the selected results are theorems. The [frozen challenge](../input/Challenge.lean) stays outside the solution package.

The [joint check](verify) includes branches outside the integrated library. Use `./verify` for the full source tree after writers have finished. During parallel development, use a distinct label and an isolated copy.

```sh
./verify --snapshot --checked --label review
snapshot=$(cat .lake/verified-review)
manifest="$PWD/../work/check/review.sha256"
(cd "$snapshot" && shasum -a 256 -c -s "$manifest")
```

The optional `--checked` flag selects the import-closed subset whose local compiled objects are at least as recent as their source. Lake then checks the dependency graph and builds the selected targets. A successful run saves the covered count, imported entry points and source digests under `../work/check/`. The digest manifest belongs to that run. A later edit can change the active tree. The check covers theorems with hypotheses too, so consult the [status](../work/STATE.md) for the mathematical scope.

## Comparator

The [main configuration](comparator-unique.json) requests only `exists_unique_cft_limit`. It uses the same three permitted axioms as [Verify.lean](Verify.lean). The unmodified challenge is loaded independently of the solution.

```sh
LEAN_NUM_THREADS=1 lake --no-cache build +UniqueCFT.Comparator.Unique
./check ../work/check/UniqueAxioms.lean -DwarningAsError=true
LEAN_NUM_THREADS=1 lake --no-cache comparator --config comparator-unique.json --json
```

The two individual checks cover [scaling_limit_has_dimension](comparator-dimension.json) and [spin_exponent_above_free](comparator-exponent.json). The [combined configuration](comparator.json) uses the same statements. Neither configuration asserts that a full limit exists.

```sh
LEAN_NUM_THREADS=2 lake --no-cache comparator --config comparator.json --json
```

On this macOS host the trusted local run adds `--inadvisably-no-sandbox` because the Linux sandbox is unavailable. The report records this setting separately from the statement, axiom and default Lean kernel checks.
