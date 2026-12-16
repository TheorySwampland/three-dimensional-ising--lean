import UniqueCFT.Analysis.ConcaveArm.Counterexample
import UniqueCFT.Analysis.Modular.Strong
import UniqueCFT.Analysis.Modular.Tail
import UniqueCFT.Comparator
import UniqueCFT.Conformal.Diamond.Conformal
import UniqueCFT.Conformal.Domain.Trace
import UniqueCFT.Conformal.Domain.Tube
import UniqueCFT.Conformal.Domain.Uniform
import UniqueCFT.Conformal.LowOrderPatch
import UniqueCFT.Conformal.ObservationBoundDensityMask
import UniqueCFT.Conformal.ObservationBoundGrid
import UniqueCFT.Conformal.ObservationBoundSpinError
import UniqueCFT.Conformal.Probe.Energy
import UniqueCFT.Conformal.Probe.Experiment
import UniqueCFT.Conformal.WardObservation
import UniqueCFT.Entropy.Kosaki.Extraction
import UniqueCFT.Entropy.Kosaki.PhysicalLimit
import UniqueCFT.Entropy.Kosaki.TrialLimit
import UniqueCFT.Entropy.Loop.Arm
import UniqueCFT.Entropy.Loop.Average
import UniqueCFT.Entropy.Loop.Lattice
import UniqueCFT.Entropy.Pinned.Loss
import UniqueCFT.Entropy.Strip.Lower.Convex
import UniqueCFT.Entropy.Strip.Lower.Row
import UniqueCFT.Entropy.Strip.Lower.Transfer
import UniqueCFT.Entropy.SweepAnnulus
import UniqueCFT.Entropy.SweepLower
import UniqueCFT.Entropy.WordApproximation
import UniqueCFT.Entropy.WordFlat
import UniqueCFT.Entropy.WordLimit
import UniqueCFT.Entropy.WordVacuum
import UniqueCFT.Field.MomentDeterminationCriterion
import UniqueCFT.Field.RadialPositive
import UniqueCFT.Geometry.Collar
import UniqueCFT.Geometry.LoopFamily
import UniqueCFT.Geometry.LoopRadiusTest
import UniqueCFT.Geometry.Wedge.Transport
import UniqueCFT.Lattice.Contact.Ordinary
import UniqueCFT.Lattice.Contact.Wired
import UniqueCFT.Lattice.Erasure.Buffer
import UniqueCFT.Lattice.ExternalField.BandChain
import UniqueCFT.Lattice.ExternalField.Double
import UniqueCFT.Lattice.ExternalField.PinnedLower
import UniqueCFT.Lattice.ExternalField.PinnedProduct
import UniqueCFT.Lattice.ExternalField.SurfaceEstimate
import UniqueCFT.Lattice.Mixing.ShellCost
import UniqueCFT.Lattice.Mixing.Unrestricted
import UniqueCFT.Lattice.Mutual.Ising
import UniqueCFT.Lattice.Observation.CellBall
import UniqueCFT.Lattice.Observation.CellDecay
import UniqueCFT.Lattice.Observation.CellGibbs
import UniqueCFT.Lattice.Observation.Contact
import UniqueCFT.Lattice.Observation.FourthWindow
import UniqueCFT.Lattice.Observation.HitLaw
import UniqueCFT.Lattice.Observation.SignalGridStep
import UniqueCFT.Lattice.Overlap.Cell
import UniqueCFT.Lattice.Overlap.Local
import UniqueCFT.Lattice.Pinned.DiskCover
import UniqueCFT.Lattice.PlanePinProduct
import UniqueCFT.Lattice.PlaneRecord
import UniqueCFT.Lattice.PlaneShellCut
import UniqueCFT.Lattice.Record.Separated
import UniqueCFT.Lattice.Report.Flat
import UniqueCFT.Lattice.Strip.Bounds
import UniqueCFT.Lattice.Transfer.Reading
import UniqueCFT.Lattice.TubeIsing
import UniqueCFT.Limit.DilationUnit
import UniqueCFT.Limit.OrbitRatio
import UniqueCFT.Model.Equality
import UniqueCFT.Model.Loop
import UniqueCFT.Model.Observation
import UniqueCFT.Model.OrbitReading
import UniqueCFT.Model.SpinExponent
import UniqueCFT.Observation.Collision.Kernel
import UniqueCFT.Observation.Entropy.Comparison
import UniqueCFT.Observation.Entropy.Mask
import UniqueCFT.Observation.Entropy.TensorChange
import UniqueCFT.Observation.FiniteDifference.Path
import UniqueCFT.Observation.FiniteDifference.ReportBound
import UniqueCFT.Observation.MaskLogWitness
import UniqueCFT.Observation.MaskMirrorMixture
import UniqueCFT.Selection.ChartLength
import UniqueCFT.Selection.ChartPosterior
import UniqueCFT.Selection.ChartPosteriorReadout
import UniqueCFT.Selection.ChartSplit
import UniqueCFT.Selection.ChartWardInduced
import UniqueCFT.Selection.ChartWardTransfer
import UniqueCFT.Selection.Loop.Prefix
import UniqueCFT.Selection.PotentialAperture
import UniqueCFT.Selection.PotentialBudget
import UniqueCFT.Selection.PotentialDifferential
import UniqueCFT.Selection.PotentialExperiment
import UniqueCFT.Selection.PotentialRange
import UniqueCFT.Selection.PotentialRaw
import UniqueCFT
import UniqueCFT.Comparator
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Audit the integrated results independently of the challenge environment. -/

set_option autoImplicit false

open Lean UniqueCFT in
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  for name in modules do
    let path := name.toString.splitOn "."
    if path.contains "Reference" || path.contains "Challenge" then
      throwError "Unexpected reference in the proof dependency graph {name}"
  let own := modules.filter fun m => m.getRoot == `UniqueCFT
  IO.println s!"Checked {own.size} project modules in {modules.size} imports."
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  let mut theoremCount := 0
  for modName in modules, data in env.header.moduleData do
    if modName.getRoot == `UniqueCFT then
      for decl in data.constNames do
        if let some info := env.find? decl then
          if info.isAxiom then
            throwError "New axiom {decl} in {modName}"
          if info.isTheorem then
            theoremCount := theoremCount + 1
            for ax in (← collectAxioms decl) do
              unless permitted.contains ax do
                throwError "Unpermitted axiom {ax} in {decl}"
  IO.println s!"Checked dependencies of {theoremCount} local theorem declarations."
  let results : Array Name := #[
    ``critical_state_nonempty,
    ``non_gaussian_of_weak_limit,
    ``full_weak_limit_has_dimension,
    ``scaling_limit_has_dimension,
    ``GeometricLimit.full_of_fixed_three,
    ``magneticLimitSet_compact,
    ``magneticLimitSet_connected,
    ``unique_variance_iff_cosine_clusters,
    ``unique_variance_iff_even_moment_clusters,
    ``positive_laplace_convergence_iff_exists_full,
    ``locally_uniform_two_point,
    ``not_coulomb,
    ``TwoPoint.root_sliding_power,
    ``TwoPoint.strict_dimension_bounds,
    ``TwoPoint.full_spin_asymptotics,
    ``uniform_spin_exponent_bounds,
    ``spin_exponent_bounds,
    ``spin_exponent_unique,
    ``spin_log_slope,
    ``unique_anomalous_dimension,
    ``scale_tangent_of_potential,
    ``full_limit_of_countable_equality,
    ``Entropy.strong_subadditivity,
    ``planeEntropy_submodular,
    ``planeStripEntropy,
    ``planeStripRate_concave,
    ``planeStripRate_monotone,
    ``planeStripGap_lower,
    ``planeStripGap_upper,
    ``planeEntropy_ae_straightSweep,
    ``tendsto_planeBoxDensity,
    ``Mixing.exists_even_odd_boxes,
    ``Mixing.exists_even_odd_exterior,
    ``ConcaveArm.tendsto_shell_cost,
    ``Geometry.LoopExperiment.difference_of_collars,
    ``Diamond.HasDiamondData.conformal,
    ``CosineObservationGridsInBall.conformal,
    ``conformal_iff_higher_even_local_time_ward,
    ``VanishingCosineVariation.characteristic_ward,
    ``CosineObservationTables.conformal,
    ``unique_cft_of_full_observations,
    ``unique_cft_of_loops,
    ``unique_cft_iff_normalized_field,
    ``unique_cft_iff_uniqueness_and_ward,
    ``unique_cft_iff_two_meshes_and_ward,
    ``HasUniqueCFTLimit.every_limit,
    ``QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.scaling_limit_has_dimension,
    ``QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.spin_exponent_above_free]
  for name in results do
    unless (env.find? name).any (·.isTheorem) do
      throwError "Expected a theorem {name}"
    for ax in (← collectAxioms name) do
      unless permitted.contains ax do
        throwError "Unpermitted axiom {ax} in {name}"
  IO.println s!"Checked {results.size} theorem dependencies against {permitted}."
