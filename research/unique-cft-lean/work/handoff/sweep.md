# Straight sweep and contact transfer

Checked incrementally on 2026-12-15. Module paths are relative to
`output/UniqueCFT/`. These results supply parts of the uniqueness proof.
The full theorem remains open in this unit.

## Lattice estimate

`Lattice/SweepIsing` is the entry for an arbitrary `CriticalState`.
`planeEntropy_straightSweep` and `planeEntropy_contact_limit_at` hold at
every positive radius. The disk integral, corrected monotonicity,
asymptotic slope and integrated contact bound use the actual plane entropy
and the proved exterior comparison.

* `Entropy/Submodular` and `SubmodularInfo` contain the finite-set increment
  and conditional information identities.
* `Entropy/SweepSample`, `SweepUnfold`, `SweepMean` and `SweepRoot` implement
  the common angular and cell law. `SweepContinuity.ae_avoid_circle` removes
  the boundary coincidences at an arbitrary nonconcentric circle.
  `SweepResult` identifies the rooted derivative with the straight sweep.
* `Entropy/TubeRegion`, `TubeCost`, `TubeRate`, `TubeContact` and
  `TubeExcess` treat finite sweeps and the long-arm limit. The separate
  `SweepArm.ArmLaw` interface also applies to continuum contact readings.
* `Entropy/SweepUpper` and the disk and annulus arguments use the circular
  exterior estimate from `Lattice/Pinned/Disk`. `Lattice/Strip/Critical`
  supplies the strip ceiling for the same critical state.

## Continuum comparison

The main entry is `Model/WindowTrial`, built on
`Lattice/ContactTransfer/Actual`, `Window`, `Endpoint` and `Log`. The compact probes keep the whole conditioning
disk. Only the subtracted reading requires exterior localization. It
suffices to localize in strictly larger open windows.

* `Entropy/Contact/Motion` and `Rotate` transport the variational formula
  and trial criteria by a unitary. `Covariance` and `Scale` give the
  translation and scale identities. `PlanarLocal.straight` in `Seam`
  derives the three gluing laws from a disk cover away from one circle.
* `Entropy/Contact/Exhaust` exhausts one arm at a time after adjoining the
  disk. `Basis`, `Radius` and `Regular` use countably many basic windows and
  rational enlargements. They give a countable exceptional set independent
  of both arm lengths and of the approximating sequence.
* `WindowTrials.net` implies the moving-radius lower bound for the full
  extended-real contact. `WindowTrials.detects` keeps one member of a fixed
  countable family on the left and detects every strict positive lower
  test. `probeInfo_uniform_moving` uses `PlaneSeparatedBound` to control its
  information uniformly over all right-arm lengths.
* `NetTrials.armLaw_of_log` applies to the one sequence in `Model/Contact`.
  `PhysicalContact` is an alternative sufficient criterion using
  whole-window word recovery.

## Physical window

`ContactTransfer.disk_recovers` and `joint_recovers` use an arbitrary
subsequential scaling limit, its reciprocal mesh and the actual plane
net of any `Records` of the same field law. They hold for all converging
radii, every orientation and every displacement in the lattice cell.

* `Entropy/Contact/Diagonal` and `Triple` yield
  `StripWindow.Recovers.of_inner`. The diagonal chooses a common sequence
  of finite Gibbs boxes for all variational tests by approximating
  their three real scalar readings.
* `Lattice/ContactTransfer/Margin` and `Sampling` give interior and
  exterior margins despite the displacement and radius change.
  `Compact` closes the inner test on the full disk and on the joint
  disk and left probe. `Lattice/Strip/Window/Subselection` permits a
  new coupling on every proposed subsequence.
* `StripWindow.PatchLocalization` in `Lattice/Strip/Window/OuterMargin`
  is proved for every actual mesh in `Window/Actual`. `Trivial` and
  `Open` cover an empty component with a scalar trial. `OuterPanel` and
  `ContactTransfer/Actual` apply this criterion to rectangles and to
  disks respectively.
* `Model/WindowTrial` transports the rectangular and disk trials to the
  same magnetic plane on the Wightman vacuum space.
  `GNS.window_trials` takes a coupling on the mesh of choice.
  `BalancedTangent.physical_window_trials h hR` uses the actual oriented
  plane on the full original mesh. Its variant with suffix `_extract`
  uses any strictly increasing extraction and the identical plane.
  Neither needs an extra localization assumption. `Entropy/Contact/Transfer`
  transports finite information, the variational integral and the full
  inclusion charge across unitary changes of Hilbert space.

## Dilation

`Model/WindowScale` identifies the action of true scale covariance on
the completed plane using the inverse of the spacetime unitary.
`Model/WindowSlope` matches the reconstructed strip to the physical
reading and gives the exact unit-radius arm slope under saturation.
`Model/WindowLower` needs only one pulse row to bound the extended
contact slope below by half the unit strip reading.

## Isolated cut

`Entropy/Isolated/StripRate.eraseCost_strip_rate` evaluates the limit of
the difference between two lattice deletion costs per period. Fixed
horizontal extensions disappear because their area is bounded. The
residual rate is at most the width deficit times the period length.

`Exterior` and `Open` give the finite-factor exterior information limit
on increasing open regions, including unbounded sets. `Continuity`
extends it to a matrix-approximable probe with one finite initial
reading. `Extension.charge_of_nested` passes the double inner-window
comparison to the true inclusion charge using that uniform deficit
bound and the compactly supported matrix approximants.

## Local algebra

`Entropy/Planar/Diagonal/Hull` proves equivalence of finite strong-star
tests and internal matrix approximation on a separable Hilbert space.
`exists_matrices_of_limitHull` retains the support of every outer index.
`Entropy/Planar/Nested/System` proves monotonicity of update stages under
simultaneous enlargement of core and reference window. `Nested/Separate`
gives commutation of disjoint updates, assuming the record splitting and
reference laws of the system.

`Conformal/Strict/Diagonal` identifies modular conjugation on the middle
row of a uniformly averaged panel. The proof uses a common map on the
entire matrix commutant orbit and an algebraic right-orbit witness in
every standard corner. `Conformal/Pressure/Orbit/Diagonal` transports the
vacuum diagonal of a two-state panel, allowing singular states.
`Orbit/Score` identifies both variational suprema for arbitrary vector
states. `Orbit/Scaling` proves covariance of the positive generator
cost under modular motion, including infinite cost. `Split/Dyadic`
bounds the error of real orbit averages by a fourth-root modulus.

## Verification

From `output/`, use `./check ../draft/SweepAudit.lean -DwarningAsError=true`
to print the axiom lists of the selected statements. Use `./layer` to
check the module order. The coordinator runs the joint build and Comparator.

## Handoff at 12.02 UTC

The last incremental check passed on
`output/UniqueCFT/Model/FiniteArm/Physical.lean` with
`./check UniqueCFT/Model/FiniteArm/Physical.lean -DwarningAsError=true`
from `output/`. This module supplies `GNS.completed_net_trials`,
`Selection.FiniteArm.SpatialTables.of_completed` and
`Selection.FiniteArm.UniformTables.of_completed`.
The latter removes all net and trial assumptions from the finite-arm
criterion except the actual positive-step geometric comparisons.
The next target is to construct
`Selection.FiniteArm.CompletedSteps (completedGround hμ hR).net P A a b N`
uniformly for the tangents and base-reading bounds in
`UniformTables.of_completed`. Its missing input is a guarded sequence of
fixed-step tables with both the short cost and the cap estimate.
Coordinate with compact_orbit and the main agent before resuming.

All files listed in this handoff are in the shared working tree. No
commit or merge was attempted. In particular the last files
`Geometry/Pulse/Dilation`, `Entropy/Contact/ScaledLaw`,
`Model/WindowScale`, `Model/WindowSlope`, `Model/WindowLower` and
`Model/FiniteArm/Physical` are new and require inclusion in integration.
The last audit of `draft/SweepAudit.lean` covered 55 theorems through
`Model/WindowLower`, all reporting only propext, Classical.choice and
Quot.sound. The later `Model/FiniteArm/Physical` passed its own strict
check and is not in that audit. The latest local layer run covered
4555 files before these last additions. No joint build, full uniqueness
proof or Comparator run was performed by this agent.
No active local check remains.

## Continuation at 12.42 UTC

Strict incremental checks passed on the following new modules in the
shared working tree. No merge, commit or axiom audit was run by this
agent in this continuation.

* `Entropy/Pulse/Short/Amplitude`, `Entropy/FiniteArm/Extension`,
  `Conformal/Modular/Table/Tile/Finite`, `Lattice/FiniteArm/{Charge,Cap}`
  and `Model/FiniteArm/{Price,Adjacent,Window,Rate,Dyadic,Trial,Lattice,Result}`
  realize the short-arm and cap expenses using a lattice excess at
  strictly positive lengths. The entry
  `Selection.FiniteArm.PolygonMean.of_stages` gives
  `UniformTangents ν φ α p physicalStrip` from the polygonal mean,
  the scalar conditions and `PhysicalStages ν φ`. The latter quantifies
  `StageRows` on physical reconstructions with `IsolatedCost` and
  `ThinRange`. The upper-level agent is coordinating its proof. This
  replaces the previous proposed next step on `CompletedSteps`.
* `Geometry/Pulse/LayerIntegral` controls the total L¹ change on a
  recursive layer using the two short collars and the unchanged center.
* `Entropy/Loop/Fillet/{Axis,TangentRay,Boundary,Section,Graph,Motion,Tie}`
  prove the rotated graph description of the joined shoulders,
  `pressure_shape`, `move_arc_height`, `move_tail_height` and
  `height_untied` including the zero opening in the last result.
* `Entropy/Loop/Corner/{Strip,StripCost,StripRate,Profile,ProfileRate}`
  prove the one-sided force identity for any bounded measurable untied
  front in a semi-infinite strip. The graph changes a bounded region
  of a long rectangle. Subtracting the length times `stripRate` then
  applying `Flux.change_zero` identifies the integrated pressure. The
  specialization `cap_four` splits a truncated shoulder of any
  nonnegative radius into the four readings requested by full.

## Continuation at 12.49 UTC

`Model/TrialRows.physical_stages` supplies the remaining stages by
reflection. The main agent's `Model/AngularLimit` already calls
`PolygonMean.of_stages` with this proof.

`Entropy/Loop/Corner/{ProfileHalf,ProfileFirst,GraphLip}` passed strict
incremental checks. The first truncated shoulder reading is bounded by
a fixed site bound on a finite interval and by the actual half-disk
test of radius y/2 farther along the ray. Its integral tends to the
integrated one-sided reading of the isolated shoulder even for radius
zero. The inverse height on the centered graph is globally Lipschitz,
hence takes null sets to null sets.

## Continuation at 13.09 UTC

The following additional modules passed strict incremental checks.

* `Entropy/Loop/Corner/Depth` uses the Lipschitz inverse and the actual
  rigid motion to pull the almost-everywhere pressure identity back to
  the ordinary shoulder. `Lattice/Loop/Corner/Left.left_eq` specializes
  this to the critical plane using the pivot bound. These inputs were
  sent to full.
* `Lattice/Strip/Window/Mixed/{Support,Algebra,Recover,Combine,Trial,Rotation,Inner}`
  prove `Mixed.inner_of_interior`. Four strict interior conditions recover
  every physical trial with both records preserved on the same sample.
  The near-boundary resampling support uses the quantum core only.
  The two measured parts are available to field multiplication. These
  results use twopoint's `Entropy/MatrixRecord{Closure,Dense}`.
* `Lattice/Strip/Window/Mixed/{Keep,Checks,Near,Witness,Commutation}`
  handle the outer comparison. Endpoints sit inside larger sampling
  windows, whose only role is the uniform density approximation. The
  exterior test algebras localize the weak limit to the two original
  stages by the physical duality proved by law. The final comparison
  words use those stages. Ding supplied `Mixed/{Multiplier,Exterior}`.

All modules are uncommitted in the shared working tree. No axiom
inspection or Comparator was run by this agent during continuation.

`Lattice/Strip/Window/Mixed/{Restriction,Outer}` passed strict
checks at 13.10 UTC. `Mixed.outer` proves the actual outer comparison
for both measured endpoints. The lattice sites need only be eventually
inside every open neighborhood of the quantum core and of the full
recorded window, respectively. The measured and unmeasured parts can
share a boundary. Sampling, rotation and averaging are with twopoint.

## Continuation at 13.44 UTC

Rigidity-null (3)–(5) now has the following strict incremental checks.

* `Lattice/Report/Null/{Field,Move,Cut,Atom,Screen,Flux,Expectation}`
  construct actual magnetic lifts of finitely supported alphabet
  readings, compare finite table regressions and bound the error from
  freezing inner letters of a distant posterior.
* `Model/Report/Null/{Box,Mean,Vanish,Influence,Remote,Decay,Detect,Read}`
  give `coordinates_iff`. The common kernel of all radial coordinates is
  the rapidly invisible subspace, on a physical fixed kernel and lawful
  posterior. The two directions use the separating sphere projection,
  and the influence estimate against all remote bounded magnetic tests.
  The local input is locality's single-letter inequality.
* `Model/Report/Null/{Compare,Defect,Correlation,SeriesBound,Estimate,Bridge,Predict}`
  supply `predict_coordinate`, all levels on every bounded magnetic
  series. The finite covariance input is ding's conditional two-field
  estimate. Orbit supplies `predict_pair` and the actual posterior
  predictor. The passage to arbitrary bounded series is via quantitative
  L² truncation and uniform essential bounds.
* `Model/Report/Null/{Reweight,Regrid,RegionPair,CoarsePair}` give exact
  radial-coordinate transfer through a physical reverse step once the
  finite word identity outside the box is given. The inward magnetic
  pullback preserves the packet radius and the uniform bound on each
  layer. Central supplies `coarse` and its preservation of localization.

Orbit is writing the remaining exact word identity in
`Model/Report/Null/Word`. Integration file `Model/Report/Null/Dilate`
is present but has **not yet been checked** as of this note. All
modules remain in the shared working tree, without any new axiom or
Comparator run by this agent. Central handles the spectral assembly.

At 13.46 UTC `Model/Report/Null/Dilate` passed a strict incremental
check with orbit's `Word`. Both predictor and coarse-step identities
have been handed to central for the physical spectral assembly.

## Continuation at 14.26 UTC

Additional strict incremental checks include
`Model/Report/Null/{FiniteReading,Difference}`, completing the finite
difference transfer from the ordinary magnetic shell to alphabet
readings. Central and compact_orbit received the signatures.

The following submodules of `Lattice/Report/Arc/` have passed strict
incremental checking.

* `Differential,Taylor,Report` supply the two-ring derivative, tensor
  evaluation, and the normalized Taylor expansion of the actual
  analytic block probabilities.
* `Exponential,Normalizer,Resampling,Score,Project,FiniteScore,Covariance,Derivative`
  give the exact finite-box posterior derivative over a general finite
  coefficient algebra. The score centers are canceled at the final
  normalization. The probability product and the resampling energy
  are both differentiated.
* `Cylinder,Insertion,ScoreZero,EraseScore,ArbitraryScore` realize the
  gain insertion and kill it by observed-letter resampling. The
  weighted row sum vanishes before the posterior limit. The general
  direction version was sent to reflection.
* `ResamplingSum,Spatial,Response,Control,LimitResponse` give the
  exact spatial expansion and dominated passage to the infinite
  posterior on every table.
* `Separation/Summable,WeightLimit,SeriesWeight,CellLimit,SelectScore,BalanceLimit,ProjectLimit`
  establish the strong seminorm limit and identify the projected
  posterior. `Posterior.Solved.balance_limit` in ProjectLimit uses
  the real finite-box separation bounds proved by ward. The earlier
  `Arc.cell_limit` was renamed `series_cell_limit` for compatibility
  with EdgeDensity. The directly affected files were rechecked.
* `Stationary,LayerUnique,PhysicalContract,Susceptibility`, and
  `Model/Report/Arc/Unique` give uniqueness of continuous normalized
  invariant real outputs on any physical finite arc for all sufficiently
  large widths at strictly bounded gain. No density assumption on the
  derivative projection is needed. `Susceptible` is the absolute
  correlation bound requested from orbit.

`ActionLimit,ActionEdge,ResponseUnique` are under active development
to assemble rigidity-arc (5). No top-level verification has been
attempted here, and all files are still in the shared working tree.

## Continuation at 14.39 UTC

`Arc/{ActionLimit,ActionEdge,ResponseUnique,Expectation}` passed
their first strict checks. `Posterior.expectation` establishes the
stationary expectation response by uniqueness over the source algebra,
including the derivative of a moving input. `Arc/Far/{BundleDerivative,
ExteriorWeight,ExteriorGrid,Interior,BundleResponse}` are strictly checked,
including the exact marked-product decomposition into translated
one-slot insertions and an exterior sum on the lattice and grid.

A later upstream check found that the physical density satisfies the
ratio identity without the initial exponential assumption. The
derivative chain was upgraded to use `Ratio` on the source and
`RapidZero` on the difference of the transported density and the
source. `Arc/RatioEnergy` establishes the full-word score by telescoping
the one-letter ratio. `ResamplingSum`, `Response`, and `LimitResponse`
passed their repeat checks. The downstream rechecks of
`BalanceLimit,ProjectLimit,ActionEdge,Expectation` remain in the queue.
`Arc/WordProject` was strictly checked. `Arc/InsertionDensity` is also
in the queue for the observed-letter derivative's parity. The physical
law and spin/rotation action come from ding, excursion and ward.
No axiom or Comparator audit has been run here.

## Continuation at 14.59 UTC

All repeat checks through `Arc/Expectation` passed with the physical
`Ratio` input and the rapid transported difference, including
`BalanceLimit`, `ProjectLimit`, `ActionEdge` and `InsertionDensity`.
The additional files `Arc/Far/{GridResponse,MeanSpatial}` and
`Model/Report/Null/MeanSpatial` passed. In
`Model/Report/Spatial/{ArcSymmetry,ArcInsertion,ArcDensity,ArcResponse,
ArcExpectation,ArcGrid}`, all strict incremental checks passed.
In particular `CubeChart.arc_density_response` supplies the centered
symmetric density, susceptibility and the response formula for every
moving local observable from the upper and lower physical arc laws,
the lower radial family and posterior uniqueness. The mean boundary
bound uses the actual level family. The normalized lattice decomposition
`CubeChart.arc_grid_response` keeps both scales independent.

For the remaining multipoint induction, `Model/Report/Profile/InnerFrame`
and `Model/Report/Null/InnerLegs` passed. Files
`Model/Report/Null/{InnerSample,InnerSeries}` and
`Model/Report/Spatial/ArcSample` are written and still under validation.
The intended consumers are law, finite_mixing, orbit and variation.
The upper scalar section remains F.pairSection. The physical levels in
the lower profile use G, with the shifted input tuple represented by
LevelFamily.projectedFrame. The entrance for the outer sum is
Profile.outerLegs. Keep all files and caches in place. No global build,
axiom audit or comparator was attempted in this role.

## Continuation at 15.08 UTC

`Model/Report/Null/{InnerSample,InnerSeries}` and
`Model/Report/Spatial/ArcSample` passed. The exact powers in the two
sums are `k+i+j` and `k/(d+1)+i`. The normalized exterior sum uses
`Profile.outerLegs`, and the interior is the actual `Null.innerValue`.
The final strict check of `InnerSeries` uses the augmented spectral
cutoff `insert 3 (retainedLevels hμ hcf 0 m)`. law's `InnerExtract`
now consumes this statement.

`Analysis/Rigidity/Ward/OffsetSplit` and the first version of
`Model/Report/Spatial/ArcOffset` passed. The first version used
about 155 seconds in Lean. An alternative using `Split.of_eventually`
is under incremental recheck. `Model/Report/Spatial/ArcSplit` is
written for the physical offsets, waiting for ding's `ArcInterior`.
central's `ArcExterior` has passed. variation consumes
`L.arc_split` in `ArcAscent`. No changes to the other units or
shared entry point have been made.

## Continuation at 15.10 UTC

The optimized `ArcOffset` passed and now directly applies
`Rigidity.Ward.Split.of_eventually`. Only `ArcSplit` awaits its
first check. It needs ding's `ArcInterior`, whose other prerequisites
include `ArcInnerFrame`. The latter has a LevelFamily bridge in
preparation by geometry_gap. No older draft needs to be restored.

## Continuation at 15.26 UTC

`Model/Report/Spatial/{ArcProjectedSplit,ArcSplit}` passed strict
incremental checks. `L.arc_projected_split` consumes the physical
`ArcProjectedInterior`, `ArcExterior` and `ArcOffset` estimates.
`L.arc_split` supplies the remaining frame estimate from the actual
`L.arc_inner_frame` theorem. variation wrapped the same projected
split in `ArcProjectedRise` and discharges the frame estimate in
`ArcAscent`. The latter file belongs to variation. There are no
pending checks or known unfinished files in this role. All sources
remain uncommitted. Top-level closure, axiom checks and Comparator
are outside this role.

## Continuation at 15.45 UTC

`Analysis/Rigidity/Velocity/{CircuitSample,CircuitTest,CircuitSum,
CircuitShortest,ProjectPrice}` passed incremental strict checks.
ding factored the common part of `CircuitSample` into
`CircuitSampleFull` and rechecked it. ward's second circuit test was
separated to `CircuitAbelTest`. The restored `CircuitTest` contains
the support-cardinality and occupied-vertex estimates and passed a
fresh strict check. The charge lemma `Pass.price N hd hq he` takes
the outer radius exponentially small in the tolerance and bounds the
cumulative loss uniformly at the stopping level, including its next
interpolation endpoint. These velocity estimates are local lemmas.
The aggregate proof and final checks remain with the main agent.

## Continuation at 15.51 UTC

`Analysis/Rigidity/Chain/TariffShort` passed strict checking.
`Tariff.short_of_fee` proves a uniform radius below which every
essential edge of a shortest profitable chain is short. The estimate
allows either endpoint residual to vanish. gaussian integrated it in
`TariffBound`, which belongs to that role.

Across the 143 modules listed for this continuation since 12.42 UTC,
each source has a corresponding compiled object at least as recent.
Three direct imports had been revised since their clients were last
checked. Fresh incremental checks passed on `Lattice/Report/Arc/Control`,
`Lattice/Report/Arc/SelectScore` and `Model/Report/Null/Bridge`.
These checks cover the named modules only. No joint audit or Comparator
was run in this role. The main agent is integrating `Model/UniqueLimit`.
No unfinished local check or pending source edit remains. All files
stay in the shared working tree without a commit.

The main agent's `work/check/unique-incremental.log` now records
successful incremental checks for `Model.UniqueLimit` and
`Comparator.Unique` at 15.51 UTC. This supersedes the earlier open-goal
notes for local elaboration. See the main handoff for the status of
the separate axiom and Comparator checks.
