# Coulomb and radial estimate

2026-12-15 12:02 UTC. Stopped at Owner's request. All paths below are relative to
`output/UniqueCFT/`. Changes are in the shared working tree, with no commit by
Lacia. No background check remains running on this branch.

## Next statement

In `Lattice/Inner/Radial/Lower.lean` import
`UniqueCFT.Lattice.Inner.Radial.Estimate` and, when available,
`UniqueCFT.Entropy.Inner.Radial.Symmetry`. Work in
`UniqueCFT.Selection.FiniteArm` with the opens from Estimate.

```lean
theorem RadialFormula.lower {ν : CriticalState} {p : ℝ} (h : RadialFormula ν)
    (hp : p ∈ Ioc (0 : ℝ) 1) : RadialLower ν p 8 := by
  intro n hn q hq
  filter_upwards [h n hn q hq, ae_restrict_mem measurableSet_Iio] with t hd ht
  have hu : exp t < q := (Real.lt_log_iff_exp_lt hq).mp ht
  rw [hd]
  refine radial_derivative_lower ν hn hp hu ?_
  intro θ
  unfold radialDrop
  rw [rootCost_arc_reflect (planeStripEntropy ν) (planeEntropy_horizontalFlip ν)
    hn (radial_side_pos hn hu) (exp_pos t) θ]
```

This sketch was not compiled. The arc reflection theorem was requested from
twopoint. Its module was not present at the stop. Check the twopoint handoff
before resuming. The geometry uses reflection through the bisector of the
first arc, finite edge reversal, and invariance of orientation averaging.

## Verified lower bound

All seven new unmerged modules `Entropy/Inner/Radial/{Weight,Angular,Integral}`
and `Lattice/Inner/Radial/{Definition,Formula,Drop,Estimate}` passed separate
`./check UniqueCFT/.../File.lean -DwarningAsError=true`. The main pointwise
result is `radial_derivative_lower ν hn hp ht he`. It proves the lower side of
polygon.md (3) from the right-hand side of (2) and arc reflection. The leading
coefficient is exactly π. The error constant is 8 for every 0 < p ≤ 1.
The short-arm bound is proved by actual tube containment.
`RadialFormula ν` and `RadialLower ν p K` are propositions only.

## Open input

The signed support variation (2) for the actual rounded polygon remains open.
See `20261214-absolute-magnetization/work/{polygon,support}.md` and the exact
target `Lattice/Inner/Radial/Formula.lean`. Coordinate with euclidean and root.
One possible route is to recenter the polygon at its symmetry center so that at
fixed inradius it shrinks with r. Each moving arc is parametrized by
`(q-r) * (tan (turn n / 2) + i) + capPoint r 0 θ` and has absolute Jacobian
`r * radialWeight n θ`. Show that the removed layer partitions into the 2n
rotates of this chart. Bound the two one-sided entropy differences by the
fixed endpoint root integral through submodularity and use differentiability
almost everywhere. `Entropy/Inner/Polygon/{Root,Null,Stability,Radial}` give
root increments, null ties, stability under thickening and absolute continuity.
The route is unverified. The upper estimate (4) and the final uniqueness proof
remain open too.

## Previous verified work

* `Lattice/Inner/Rectangle/Finite` and the other Rectangle files prove
  `UniqueCFT.Entropy.Sweep.Inner.Polygon.finite_rectangle ν` via two disk
  openings with protected bands. twopoint contributed Pin and ssa contributed
  Average, Shrink and Small. The finite and physical statements passed strict
  checks and the axiom audit found only propext, Classical.choice and Quot.sound.
* `Entropy/Pulse/Short/LongStrip` restores the original LongStrip theorem after
  a filename collision with another collaborator's Rate. The restored module
  passed the strict check. ssa updated the consumers in Short/Lower and
  Lattice/Strip/Lower/Long. The latter passed its axiom audit before the rename.
* Earlier checked entries include Field/Coulomb and Model/Exponent,
  Geometry/Killing, Field/GNS, Conformal/Diamond/Future,
  Entropy/Planar/Matrix, Entropy/FiniteChain/Panel{Entry,Score,Trace},
  Lattice/Strip/Window/Germ* and Interior, Conformal/Transfer/{HeatProxy,
  ShiftProxy,Reality*,Bilateral/Real}, and Conformal/Magnetic/FixedPlane.
  These files remain in the shared tree. Their conditional interfaces are
  distinct from the still open lattice uniqueness theorem.
* The latest layer audit on this branch passed before the seven new radial
  modules. Repeat it with the full unit after resuming.

## 2026-12-15 12:47 UTC progress

The replacement team closed the two radial items listed above.
`Lattice/Inner/Radial/Variation.lean` now proves `radialFormula ν` and
`radialLower ν hp`. The new geometry proves that all centered polygons
are nested, characterizes membership by a full set of support inequalities
and partitions the removed layer into exactly 2n moving arcs. This part
uses `Geometry/Polygon/Radial{,Turn,Support}`,
`Entropy/Inner/Radial/{Center,Region,Pieces,Cover,Shell}` and
`Lattice/Inner/Radial/Lower`, with twopoint providing the arc chart,
reflection, continuity, density and final variation.

`Lattice/Inner/Far/Result.lean` gives
`Selection.Loop.exists_farArmBound ν hα ha` for 0 < α ≤ 1/8 at
η = 1/1000000, c = 1/128 and D = 8, with constants K and A
uniform in the angle, sector edge and time center. `FarArmBound.restrict`
lowers η. The column proof uses sparse weak monotonicity and a reverse
history. In the four-entropy comparison the signed entry at each disk
arrival telescopes. At a fixed disk, enlarging either wing increases
the conditional information, so only disk arrivals need an ordering.
This avoids differentiation of either exterior wing. See in order
`Entropy/Inner/Far/{Column,Window,Weak,Sparse,Motion,Exchange,Pass,Track,Area,Bill,Gap,Payment,Charge}`,
`Entropy/Inner/Far/{Four,Mean,Layer,Budget,Polar,Wing}` and
`Lattice/Inner/Far/{Scale,Doubling,Result}`. Other files in these
folders were contributed by euclidean, twopoint and undertaking.

All listed modules passed the individual strict incremental check.
They remain uncommitted. The coordinator handles the integration,
axiom and Comparator checks. No full lattice uniqueness claim follows
from these estimates alone. The next assignment is vector-valued
convergence of the genuine block trials, coordinated with plane_entropy
and conformal_gap.

## 2026-12-15 13:30 UTC progress

The analytic block trials and fixed chart are in place. All paths
below are relative to `output/UniqueCFT/` and passed individual
`./check UniqueCFT/...lean -DwarningAsError=true` checks. All remain
uncommitted. No additional axiom audit or Comparator invocation was
made by this role.

* `Lattice/Report/Vector/{Trial,Derivative,Bound,Read,Limit,Value,Actual,Map}`
  prove vector approximation, compactness, and a two-point derivative
  on the actual compact domain. Use `D.block_map`,
  `D.derivative_strict B hn hw hu`, `D.derivative_compact B hn hw hu`,
  `D.derivative_read B hn hw hu h x` and
  `D.derivative_layer B hn hw hu h k y`. The last formula retains all
  layers of the derivative even though radial readout alone is not
  injective in the full Banach space.
* `Analysis/Rigidity/Calibrate` and
  `Lattice/Report/Speed/{Calibrate,Initial,Correction,Tight}` give a
  finite globally analytic calibration with a uniform comparison of
  relative gains. The number of iterations is chosen after the size
  of the calibration box. No unknown physical normalization enters
  the algorithm. Landing used this in `Model/Report/Gauge/Stable`.
* `Lattice/Report/Restart/{Moment,Output,Admit,SlopeSquare,AdmitSquare,Dilation,Contraction}`
  provide constants for admissibility and relative sensitivity before
  choosing the even probe, reserve half the admissibility budget, and
  prove simultaneous mean-square contraction by one half for the mark
  and all letters. The key inputs outside this list are
  `Tame.reference_square`, `Restart.Contractive` and the physical
  calibration proved by the other roles.
* With classification's agreement, `Model/Report/{Dynamics,History}`
  now distinguish the gain used by the physical trajectory outside the
  neighborhood from the analytic gain of its active block. The
  consumers were rechecked by classification. New modules
  `Model/Report/{Local,CalibratedOrbit,Calibrated}` prove
  `Radial.calibrated_neighborhood hs hc hx hr hp`, with active slot,
  domain, uniform half margin, `Contractive` and a unique fixed code
  for every stable tangent in the neighborhood. Sent the precise
  declaration to classification and compact_orbit. The remaining
  global uniqueness proof must use the fixed kernel, spectral
  contraction and the other fields of the original problem.

## 2026-12-15 13:42 UTC progress

The lower contact sweep uses the exact physical change of variables
in `Analysis/Repair/{Parameter,Fraction,Radius}`. The outer label equals
the inner radius plus twice the cap radius. The map to the two auxiliary
radii costs at most 32. The new physical test in
`Selection/Loop/Repair/{Tight,Definition,Side,Observation,Density,Mean,Domination}`
keeps the label bump and the common time bump inside
[191/192,193/192] in exponential coordinates. The entire charge is
jointly measurable and tested against the original law.
`Model/Loop/Repair/Lower` gives `FixedArmLimit.lower_of_uniform` and
`FixedArmLimit.lower_of_slice`, retaining the actual
`Q.lowerPrice` with the order of extraction and the late-time
thresholds needed by the geometry team. All modules passed the strict
individual incremental check. They remain uncommitted. The parent
coordinates the remaining estimate on a slice of fixed total radius.
Next assignment is the polymer Banach space with landing.

## 2026-12-15 14:12 UTC progress

The new polymer modules under `Lattice/Report/Polymer/` remain uncommitted.
Each file listed here passed its own incremental strict Lean check.
No joint audit, clean rebuild or Comparator is included.

* `{Space,Complete,Compact,Real,Projection,Embedding,Restriction,Rotation}`
  implement the complex Banach space controlled by the closed polymer ball,
  compact restriction from stronger weights, real form, compact radial
  embedding and flip equivariance.
* `{Aligned,Exterior,AlignedEstimate}` and `Lattice/Report/Arc/PosteriorBase`
  give posterior comparisons on exact boxes and polynomial screening at
  residue order. Locality handles the limit and reverse representation.
* `{Private,Root,Pinned,Actual}` prove `Polymer.actual P` and
  `Polymer.actual_states P` for every allowed report. A strictly positive
  two-stage private law realizes any given instrument. A full screen of
  three outer pin layers allows passage to the actual root law and then the
  logarithm. Every radial state lifts to a common stronger polymer ball.
* `Ratio` proves `Hidden.independent_ratio` from the spin factorization
  across a common complete pin layer. `Model/Report/TrialWeight` gives
  `Polymer.RealSpace.trial_weight hw D x`, holomorphic log weights on a
  common ball with a cubic variation bound. Landing and classification
  are integrating these estimates. The next piece is the hidden private
  table summation for an honest realized step.
* `Lattice/Report/Polymer/{PrivateLaw,ExteriorFactor,Microscope}`
  now prove `Frame.private_law`, `outerFactor_independent` and
  `microscope_sum`. For any honest step and arbitrary finite fine record
  the hidden private probability sums exactly to the letter likelihood.
  With exterior letters frozen, every mean is given by the original
  block conditional law. The correction from the exterior is strictly
  positive and independent of the active box. All three files passed
  their individual strict checks. Landing handles the trial comparison.

## 2026-12-15 14:30 UTC progress

All new modules in this group passed individual incremental checks
with warnings as errors. Changes are uncommitted and no independent
full-library validation is claimed.

* `Analysis/Rigidity/Approx/{OneVariable,FromPoly}` identify the
  last-coordinate polynomial embedding with evaluation, its partial
  derivative, its composition with a centered substitution, and the
  convergence of the resulting formal multivariate series.
* `Analysis/Rigidity/Approx/{Last,Hensel,Expansion,Correction,LiftRoot,CoordinateLine,Coordinate}`
  prove the convergent simple root theorem `Conv.simple_root` by
  Weierstrass division, and the normalized Hensel lifting theorems
  `Conv.hensel` and `Conv.hensel_at`. In the latter, if the substituted
  residual is d²c, the diagonal derivative d is nonzero and c has
  zero constant term, one can change the selected variable by d t,
  preserving every other coordinate and obtaining zero residual with
  convergent centered t divisible by c. Two divisions give the exact
  linear expansion and control the substituted formal derivative.
  The parent is using this in the triangular approximation.
* Next assignment is with harmonic, to convert a bound on all chains
  between zeros into the local primitive used in high dimension.

## 2026-12-15 15:05 UTC progress

All files listed here are uncommitted. Each passed its own incremental
check with warnings as errors. The complete proof, axioms and Comparator
remain the responsibility of the parent.

* `Analysis/Rigidity/Chain/{Primitive,Scale,Modulus,Local,Near}` and
  `Selection/ChartChain` build a corrected potential as the infimum
  of the charged work of finite paths. `Germ.chain_control` gives the
  endpoint in the classification argument under the local chain input.
* `Analysis/Rigidity/Chain/{Drop,Schedule,DropPath,Passage,Compare,Norm}`
  give `Descent.passage`, using compact optimization of reachable
  endpoints, ordered finite level schedules and an ultrafilter limit.
  `Passage.of_analytic` applies to the norm of a general analytic
  map by changing to a Euclidean norm and using the gradient descent
  theorem. This yields `Chain.Local.of_analytic` from filling bounds.
* `Analysis/Rigidity/Chain/{Radius,RadiusPrimitive,Charge,Minimize,MinimizeCost}`
  give the alternate unweighted primitive and the compact maximal
  excess principles `Bound.of_descent` and `bound_of_decrease`, the
  latter for any two-point charge continuous on the compact path set.
* `Analysis/Rigidity/Velocity/{Separation,Force,Constraints,Dual,Direction}`
  give `Velocity.dual`. A failure of the uniform speed condition
  produces a path and nonnegative edge, gradient and radial multipliers
  whose weighted force defect is strictly smaller than half the
  energy divided by the speed budget. `exists_direction` selects a
  direction with at least the average projected energy.
* `Analysis/Rigidity/Velocity/{Compression,Moment,Stress}` give
  `compress_affine`, local compression to at most d²+d+3 points,
  preserving all affine gradient tests, mass, value and weighted
  operator norms. `stress_affine`, `stress_positive` and
  `stress_skew` estimate the affine moments of the dual path.
* The next work is the local analytic bound in terms of the total
  variation of the edge tensions. A bound uniform over arbitrary
  numbers of vertices is not yet established.

## 2026-12-15 15:43 UTC progress

The following uncommitted modules in `Analysis/Rigidity/Velocity` passed
their individual strict incremental checks. There is no separate global
audit, and no claim that the original theorem has been proved here.

* `Bend, BallBend` control tension by the force defect and an arbitrarily
  small multiple of radius times the variation of the edge tensions,
  for all sufficiently small balls. `MildDual, MildUnit` derive the
  obstruction for relaxed speed and normalize radial energy to 1.
  Thus the sum of the defect multiplied by C and a quarter of the
  edge energy is strictly below one half.
* `Current, OrderedWork` express the obstruction as a balanced vector
  charge whose successive prefix sums are the oriented edge tensions.
* `Circuit, CircuitBasic, CircuitSparse, CircuitCombine, CircuitMove,
  CircuitCost, CircuitLayer, CircuitLift, CircuitInduct, CircuitCompress`
  establish `Circuit.compress E : Circuit.Sparse E`. In any fixed
  finite-dimensional real inner-product space, every ordered balanced
  charge has a positive decomposition into small balanced subfamilies,
  with uniformly controlled total transport cost along the path.
  The support bound grows by N ↦ 2 N² per dimension. The induction
  uses the packet splitting of excursion and full, the scalar pairing
  of ssa and central, the projection of undertaking and the dimension
  zero case of locality.
* `CircuitBalance, CircuitRegroup` allow any finite-dimensional mark on
  those subfamilies to be preserved in each regrouped packet in exact
  proportion to its share of the total transport budget. This does
  not by itself control arbitrary scale-dependent rates.
* `PathDual, PathCriterion, PathSample, PathSelect` use compact convex
  separation, the ordered charge criterion and the preceding
  decomposition to prove a finite-sample Lipschitz selection principle
  along paths of arbitrary length. The packet Lipschitz work estimate
  and the concrete `Path.analytic` velocities were supplied by ssa.
* `GroveSparse, GroveLine, GroveSelect` give the leaf score and the
  stronger `Grove.selection E` for an arbitrary finite family on the
  line. Equal coordinates are allowed, and the resulting selection
  is pairwise Lipschitz. The parent, euclidean and rigidity_gap
  are applying this to the inverse tree of affine velocity constraints.
  The actual mild velocity input is still separate from the abstract
  selection principle.

## 2026-12-15 15:48 UTC handback

* `Analysis/Rigidity/Chain/TariffMax.lean` proves
  `Tariff.maximal hs hv hw hb ε n p hp`. The free-end profit at fixed
  length attains a maximum on a compact set. Twopoint uses this for
  the shortest positive-profit chain.
* `Analysis/Rigidity/Chain/TariffPrimitive.lean` proves
  `Tariff.primitive hs hv hn hz hv₀ hb he h`. Nonpositive profit
  on all chains gives a weak primitive with exactly the prescribed
  coefficient ε. Gaussian is integrating the actual profit bound.
* Both passed their individual checks with warnings treated as errors.
  The current role checked that each of the 149 source modules in
  its resumed work list exists and has a local olean at least as new
  as its own source. This is a timestamp inventory only, independent
  of the team's downstream dependency and axiom audits. All changes
  remain in the shared tree without a commit. No check launched by
  this role is pending.
* The principal interfaces are `Circuit.compress E`,
  `Path.selection E`, `Grove.selection E` and `Tariff.primitive`.
  Euclidean and rigidity_gap are using the real-line selection for
  shifted leaves, and harmonic is using the weak potential to give
  center control. This role is stopping at the coordinator's request.
  Overall integration and the original theorem remain with the parent.
