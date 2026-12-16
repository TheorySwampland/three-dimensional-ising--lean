# Harmonic exclusion, contact estimates and purification

Checked on 2026-12-15. Lean module paths below start at `output/UniqueCFT/`. These results are intermediate inputs to the uniqueness proof.

## Three-dimensional harmonic exclusion

`Analysis/Harmonic*`, `Analysis/Newton*` and `Analysis/Maximum*` give the finite-puncture maximum principle using the Newton potential. `Lattice/HarmonicExclusion` combines the Coulomb fourth-kernel identity, the three pairing bounds and strict positivity somewhere to exclude the Coulomb kernel for a subsequential scaling limit. The entry point is `UniqueCFT.not_coulomb`.

## Lattice contact

* `Lattice/Contact/Ordinary` gives `Contact.exists_mean_bound` for arbitrary finite nonnegative coupling graphs with an intact complete window. The proof combines the source comparison and Harnack splitting with a reflected one-step derivative estimate, then a same-parity walk and a weighted local maximum. `Project` and `ReflectPair` expose the estimates for conditional spins and the reflection of a projected pair.
* `LayerContact` proves the unnormalized two-sheet bound via the residual expansion. `Wired` supplies a uniform buffer around the wired sets. `Erasure.exists_hit_fourth` couples the resulting hit estimate with the volume fourth moment on the same receiver window.
* `HitField`, `HitBulk` and `HitBand` give the local conditional expectation, the squared-sum budget and the cost estimate for one patch. `HitCut`, `HitGlobal`, `HitPatch` and `HitSpatial` realize the bounds from orthogonal signal cuts. `HitDose`, `HitScale` and `HitMatched` complete the scale choice and the single-band matched decay.
* `Noise`, `FieldProduct` and `BandProduct` condition on the spins and factor the Gaussian integrals for disjoint open bands. The remaining loss is the spin product constant. `BandSchedule` chooses disjoint integer bands and `BandMask` removes unread inputs. The downstream users include `Lattice/ExternalField/LocalScreening` and `Lattice/Sharp/Screen`.

## Modular analytic family

`Analysis/Modular/Analytic/Triple` gives `AnalyticFamily.triple` by extending vacuum analyticity over the dense commutant orbit and using the period-one rigidity theorem. `Criterion` factors every low-frequency cutoff through any continuous multiplier nonvanishing in the open unit interval. `Dense`, `Zero` and `Core` specialize the argument to Gaussian smoothing. `Reflection` identifies the half-translate by multiplying both sides by the injective modulus. The resulting `smoothCore_of_wave` is conditional on the wave orbit formula, supplied separately in the modular construction.

## Finite-side purification

For a matrix chart, a row of weight p and a partner P, `Entropy/Purification/Duality` proves
`t R_P(t) + (p²/t) R_{(P∨F)′}(p²/t) = p` when p and t are positive.

* `Row`, `Score` and `Graph` formulate the two trial spaces. `Projection` requires only that their common perpendicular vanish on the source.
* `Relation`, `Block` and `Perpendicular` use the upper-right block of the projection onto the orbit of a pair as an intertwiner. The two signs imply that the distance of the source to this orbit is zero. Arbitrary commuting partners and singular marginals are allowed.
* `Complement`, `Orthogonal`, `Scale` and `Split` identify the commutant score and its norm budget. `Bound`, `Integral` and `Information` integrate the row identity, including zero weights. `Entropy/WordPurifies` gives `PulseWord.Algebra.purifies` for every unit vector.

## Finite-side chain

`Conformal/FiniteChain/Result` proves `PulseWord.Algebra.finiteChain hΩ` for every unit vector in a complex Hilbert space. The third algebra can be arbitrary. The proof does not require internally approximating it by matrices.

* `Entropy/FiniteChain/Score` defines the variational score for two linear forms. `Uniform`, `Assembly`, `Compression`, `Dimension`, `Fusion` and `Chain` change the reference to the normalized trace on each finite factor. This reduces the identity to additivity of the relative entropy along two nested matrix averages.
* `Sample`, `Panel` and `Transport` realize the three forms as rows of one vector. The rows use disjoint auxiliary coordinates. Their spans increase under each normalized average. Thus the forward matrix units preserve the joint support. The reverse units can fail to preserve it.
* `Conformal/FiniteChain/Support`, `CornerScore` and `CornerLog` compress to the standard corner and identify the three logarithmic forms. `Center` and `Extension` show that the compressed centralizer is fixed by the modular group. `Block` and `Average` use that fixed action to move the coefficient of the second edge between two adjacent rows. `Triangle` and `PanelLog` establish additivity by differentiating scalar coefficients only.
* The logarithm and its derivative use `Analysis/Modular/Logarithm/`. The standard modular action is available at `Conformal/Modular/Tomita`. The generic entropy layer stays independent of the conformal layer. The final theorem combining the two belongs to `Conformal/`.

## Vacuum realization

`Conformal/WordVacuum` combines the chain and purification with `WordTransfer` and `Conformal/Modular/Pulse` to give `PulseWord.Algebra.vacuum hΩ` in every separable complex Hilbert space. `Conformal/FiniteChain/GNS` obtains separability of the actual word space from fixed-arity continuity and gives `GNS.vacuum_information R`. Separately, `Entropy/FiniteChain/FieldLaw` uses countably many real Hermite coordinates and sigma-compactness of the strong dual to obtain countable generation and `fieldLaw_separable`.

## Pressure

`Entropy/Pressure/{Model,Product,Standard,Motion,Continuity}` transfer the finite detector to an amplified Hilbert space. The same joint and product vectors work for every nested cut. `Conformal/Pressure/{Axis,Detector}` lift the positive-energy axis and half-sided action to this space.

* `Conformal/Pressure/Orbit/Result` proves `exists_orbits` for arbitrary unit vectors relative to a cyclic separating vacuum. The reference and target enter a single two-by-two matrix corner. The `00` coordinate recovers the original modular action. `Orbit/Separation` and `Dual` identify the opposite real space from the off-diagonal block of a graph projection, including singular target states. This supplies the real cocycle identity used by `Upper/Result` in the relative entropy sum rule.
* `Orbit/Split` factors a modular translate of a vector into commuting contractions from the two sides. `Split/Result` proves `HST.minima_le`. The argument bounds the sum of the two intermediate energies by the original and translated energies. A real-time phase identity, short interval averages, and a dyadic displacement bound establish this comparison even when the intermediate energies are initially unknown. Taking modular time to infinity removes the translated term.
* `Upper/Drop` uses these estimates to give both chord inequalities. The lower chord assumes finite energy and finite entropy on the two inner algebras. The detector application uses approximation to pass the mixed inequality. The unrestricted pointwise right-derivative statement `RightVariation` is a separate interface.

## Real tensor comparison

`Entropy/Kosaki/Tensor` defines the operator action on a concrete tensor realization. `Tensor/Commutation` proves the two-sided commutation theorem for real star algebras admitting full symmetric corners. `Tensor/Transfer` first tests linear relations on finitely many pure inputs using the two simultaneous orbit projections. Symmetry of the corners then converts each commutator into a relation on two pure inputs, and fullness removes the projections.

`Lattice/Strip/Window/Dual/Lift` gives the one-sided exterior bicommutant tests from actual exterior generators. `Comparison/Product` combines any two single-copy strong-star approximations on the same sampled volume. The exact finite vacuum factorization and buffer permutation imply convergence on pure inputs. `Tensor/Strong` passes to all inputs with bounds inherited from the two actions.

## Capped pulse

`Geometry/Pulse/RailSwap` exchanges the two light coordinates by affine reflection and preserves both the developed tails and the capped tube. `Entropy/Pulse/NotchSwap` uses this exchange to transport the full notch certificate, including the finite charge, via an antiunitary reflection and a translation.

`Conformal/Modular/Table/Tile/Short/Result` imports both the unmodified and modified measurements. For a schedule `r`, a vacuum certificate `v` and a cost function `G`, `Entropy.Pulse.Short.Budget r v G` packages the uniform local density bound and two summable dyadic series. `Short.Line r v z` gives the lower comparison with a straight strip of rate z. These two inputs are separate from the geometry. Their assembly uses `Conformal/Pressure/Budget/` and `Conformal/Pressure/Line`.

* At instantaneous speed margin η equal to 4⁻ⁿ, `Budget.coarse` gives the signed linear bound for every straight-ended word, including four-step straight segments. `Budget.linear` specializes this to pure pulses. Both require only the budget.
* Assuming the strip comparison, positive speed and an average speed margin at most 2η, `Budget.guard` and `Budget.modified` both give the upper rate `-z + error R G n`. The error tends to zero by `Budget.error_tendsto`. The terminal estimates hold at fixed pulse length. One may take τ equal to η/4 and k equal to (1−η)/R for n positive.
* `Entropy/Pulse/Short/Path` uses `ridge_lower` directly on the actual pulsed word. `Tile/Short/Narrow` measures the compressed lengths using just the turning points. This avoids the preliminary comparison to an averaged trajectory, the initial height correction of size h²/a and the associated endpoint comparison in `guarded.md` §3.
* `Geometry/Pulse/Short/Frame` bounds the shear at a tail by applying the moving tangent estimate and the remote value bound at the same point. No sign decomposition of the bend is needed. `Short/Stages` and `Short/Chain` use only the immediately preceding drop as a larger reference. All earlier drops are removed by monotonicity, which avoids summing their slopes. The same references also work for the final payments.
* `Short/Final` and `Short/Recovery` use overlapping plateaux on bands of endpoint distances. One full plateau covers each point, so an exact partition of unity for the reset is unnecessary. The last shift dominates the absolute original height and the requested extra depth. `Entropy/Pulse/Short/Stack` adds the measured fees and `Short/Rate` removes the endpoint contribution at fixed speed. `Short/Linear` starts the same construction at a straight pair to prove the reverse estimate.

## Verification

Run `./check ../draft/HarmonicCheck.lean -DwarningAsError=true` from `output/`. Repeat for `HarmonicContactCheck.lean`, `HarmonicAnalyticCheck.lean`, `HarmonicPurificationCheck.lean`, `HarmonicFiniteChainCheck.lean`, `HarmonicPressureCheck.lean`, `HarmonicTensorCheck.lean` and `HarmonicPulseCheck.lean`. The individual audits cover 26, 250, 33, 64, 177, 170, 87 and 177 declarations respectively. They allow the three standard axioms and reject the top-level Reference and any Challenge module. Run `./layer` to check dependency direction. The coordinator owns the full build and Comparator run.

## Stop point

All personal incremental checks have exited. No commit was made. The new modules remain in the shared working tree. The last batch is `Geometry/Pulse/RailSwap`, `Entropy/Pulse/{NotchTransport,NotchSwap}`, `Geometry/Pulse/Short/{Room,Frame,Track,Clear,Retreat,Gauge,Gate,Stages,Chain,Narrow,Final,Recovery,Flat}`, `Entropy/Pulse/Short/{Line,Budget,Path,Measure,Fee,Stack,Closure,Linear,Rate}`, `Conformal/Modular/Table/Tile/Short/Result` and `draft/HarmonicPulseCheck.lean`. The last audit passed 177 declarations and 12029 imports. The layer checker passed on 4759 modules at that point.

During concurrent edits the original straight strip lower bound at `Entropy/Pulse/Short/Rate` was overwritten. Its author restored the source in `Short/LongStrip` and checked it. The lower comparison now uses that separate path. Recheck `Entropy/Pulse/Short/Lower`, `Lattice/Strip/Lower/Long`, `Lattice/PressureLine` and `Conformal/Pressure/Line` in that order on resumption, then import the recovered line together with the payment result. The signed pulse rates themselves use `Short/Rate`.

The next upstream statement is `Entropy.Pressure.Budget.Comparison G a` in `Conformal/Pressure/Budget/Comparison`. Its remaining construction of `MovingUpper` from geometry and analysis is coordinated by conformal_gap and direct_ising. The target downstream is the physical `Short.Budget r v G` needed by `Budget.coarse`, `Budget.guard` and `Budget.modified`. Reflection owns the model row assembly. The full uniqueness theorem and Comparator have not been checked here.

## Resumed branch on 2026-12-15

Lacia continued in the same shared tree, uncommitted. Paths are relative to `output/UniqueCFT/`. All files listed through `ChartSubset` and `AnalyticSubset` here passed individual incremental `./check UniqueCFT/<path>.lean -DwarningAsError=true`. This paragraph records local elaboration only. Coordinated aggregation, the final axiom audit and Comparator belong to the main session.

### Physical opening and transfer

* Rechecked the four lower-strip dependencies listed above in their original order. `Conformal/Pressure/{VerticalRoom,LowerRoom}` transport the local algebra room across the actual rail switch and translations.
* `Entropy/Isolated/{FiniteBound,FiniteAdjacent,FiniteBudget,FiniteOrbit}` and `Entropy/Pulse/ThinRange` give finite-step costs with a nonzero intercept and sum the dyadic budget. The integration by sweep and direct_ising uses `thinRange_of_finite` and `isolatedCost_of_finite`. The compatible range versions in `Conformal/Pressure/{Thin,Opening/Result,Budget/Rectangle,ThinChoice,ThinOpening,ThinRectangle}` were coordinated with the original authors. Also checked the affected dependencies `ThinUnion`, `ThinCover`, `ThinRim`, `ThinRejoin`, `ThinRemove`, `ThinRectangle`. `ThinPlane.control` uses `ThinRange`, with `.of_control` for the old constructor.
* `Conformal/Pressure/Opening/{Inside,Capture}` prove `window_join`, `probe_join`, `capture_positive` and `capture_negative`. `Conformal/Pressure/Variation/{Plate,Pull,Direct,Focus,Wide}` carry normalized affine prices back to both physical charts. `Chart.matched_wide` allows the common opening to have any width between w and 2w. `Model/{ThinPlane,ThinAffine}` give the completed physical inputs including `GNS.completed_affine`, `BalancedTangent.affine` and `BalancedTangent.affine_price`. The integration was sent to law, profiles and the main session.

### Center potential

The analysis files below live under `Analysis/Rigidity/` and use namespace `UniqueCFT.Rigidity`.

* `Center`, `Edge`, `Strip`, `Cone`, `Work`, `Primitive`, `Chord`, `Near`, `Gain` prove a discrete Stokes formula on polygonal strips and construct a common limiting potential. Its local increment absorbs small skew error without differentiating the contraction. `Reach`, `Descent`, `Gradient`, `Assemble` use a minimum on a compact set of endpoints to get the power estimate from ordinary gradient descent without solving an ODE.
* `Curl`, `Reciprocal`, `Equivalent`, `Quadratic`, `RadialCase`, `CenterLift` connect the varying physical pairing and the Jacobian of the transverse lift. `Germ.relative` uses `M.Reciprocal B` and an analytic map. The square residual uses only the fixed pairing and remains analytic on the finite-dimensional normed subspace. `Germ.hasCenter_of_square` still needs a controlled cone and the ordinary gradient bound. `Germ.hasCenter_of_order` supplies the estimate directly for uniform transverse powers.
* `Passage`, `Straighten`, `NormalSegments`, `PowerSum`, `NearCenter` allow arbitrary short controlled paths to the zero set, local bi-Lipschitz coordinate changes, independently varying transverse powers, and a moving center. `Relative.near_centers` has uniform gain and quadratic loss and normalizes the slope coefficient to one by a small change of exponent.
* `AnalyticSupport`, `Tangential`, `SupportLift` select the least-dimensional local analytic support of any nonempty observed set. Analytic relations extend to its entire local plane. The proof uses dimension descent on a nonzero tangential derivative and a one-variable identity argument. `DiagonalTaylor`, `NormalJet`, `LeastJet`, `RegularChart`, `SupportRank` choose the first normal order nonzero arbitrarily near the base. A nonvanishing leading form on nonzero normal directions gives a direct cone and a short path. `AnalyticSupport.rank_two` needs no analytic geometry inputs beyond real analyticity and non-isolation of the observed zero subset.
* `ContractionCompare`, `ContractionProduct`, `GraphCost`, `Axis`, `AxisReduction`, `AxisKernel`, `KernelTwo` reduce a nonzero derivative by one coordinate using the inverse theorem and transport the cost with uniform norm bounds. `AnalyticSupport.near_kernel_two` works in arbitrary dimension when at some point the derivative kernel has dimension at most two. `FixedKernel` identifies that kernel with the fixed perturbations of the original differential. `Selection/ChartSubset` and `Model/Report/AnalyticSubset` select nearby points carrying an actual local energy on the physical domain.

As of 13:45 UTC the general analytic obstruction is still present. If every point has at least three neutral directions then the first nonzero normal forms may have both vanishing and nonvanishing directions, see `AnalyticSupport.Least.alternative`. Analyticity of the actual physical chart and the relative skew pairing are separately coordinated with classification and central. Do not count those inputs as unconditional.
