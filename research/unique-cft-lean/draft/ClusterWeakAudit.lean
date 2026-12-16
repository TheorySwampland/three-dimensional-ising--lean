import UniqueCFT.Lattice.Report.Lift.Invariant
import UniqueCFT.Lattice.Report.Lift.Amplitude
import UniqueCFT.Lattice.Report.Restart.Contraction
import UniqueCFT.Model.Report.RealKernel
import UniqueCFT.Lattice.Report.Lift.LevelDerivative
import UniqueCFT.Lattice.Report.Lift.Decay
import UniqueCFT.Entropy.Repair.Back
import UniqueCFT.Model.Report.Null.ShiftOrder
import UniqueCFT.Model.Report.Null.ShiftFinite
import UniqueCFT.Lattice.Report.Null.OrthogonalFixed
import UniqueCFT.Lattice.Report.Arc.ShiftRule
import UniqueCFT.Lattice.Report.Arc.RelabelRule
import UniqueCFT.Lattice.Report.Arc.Far.InteriorGrowth
import UniqueCFT.Lattice.Report.Arc.Far.UniformSpectrum
import UniqueCFT.Lattice.Report.Profile.NearProduct
import UniqueCFT.Analysis.Rigidity.Curve.IndexTests
import UniqueCFT.Analysis.Rigidity.Velocity.ScaleFamily
import UniqueCFT.Analysis.Rigidity.Velocity.ScaleField
import UniqueCFT.Analysis.Rigidity.Velocity.CircuitThresholdCriterion
import UniqueCFT.Analysis.Rigidity.Velocity.CircuitOctaveWork
import UniqueCFT.Analysis.Rigidity.Velocity.GroveVectorField
import UniqueCFT.Analysis.Rigidity.Chain.WeakCenter
import UniqueCFT.Analysis.Rigidity.Chain.WeakEuclidean
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open UniqueCFT UniqueCFT.Report
open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if (mod.toString.splitOn ".").any (fun s => s == "Challenge" || s == "Reference") then
      throwError "Unexpected reference or challenge import {mod}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls : Array Name := #[
    ``Restart.center_change, ``Restart.eventually_signal,
    ``Restart.Marker.measured_contract, ``Restart.Marker.measured_orbit,
    ``Restart.Marker.forgets, ``Restart.exists_marker, ``Restart.exists_tame_selector,
    ``Restart.Tame.output_square, ``Restart.Tame.reference_letter,
    ``Restart.Tame.reference_square, ``Restart.Marker.contractive,
    ``Lift.tendsto_integral_joint, ``Lift.exists_width, ``Lift.Width.change_limit,
    ``Lift.eventually_interior, ``Lift.Interior.response, ``Lift.Width.paired,
    ``Lift.Sound.of_slot, ``Lift.Sound.contract, ``Lift.Sound.stay,
    ``Lift.Sound.exists_fixed, ``Lift.Sound.fixed_unique, ``Lift.Sound.perturb_realized,
    ``Lift.Direction.amplitude_bound, ``Lift.deriv_of_read, ``Lift.Sound.amplitude_contract,
    ``Geometry.RepairArc.back_relates, ``Geometry.RepairArc.back_ball,
    ``Geometry.RepairArc.exists_backRadius, ``Null.real_difference,
    ``Null.Readout.span_difference, ``Null.Resampling.regularEnergy_of_span,
    ``Null.Resampling.extended_shift, ``Null.projection_fixed,
    ``Arc.Posterior.Solved.shift, ``Arc.Posterior.Solved.shift_pow,
    ``Null.Relabel.symmetricRing_of_span, ``Null.Relabel.SymmetricRing.preserves,
    ``Arc.Posterior.Solved.relabel, ``Arc.Posterior.Solved.quotient_spin,
    ``Arc.Posterior.Solved.quotient_invert, ``Arc.Posterior.Solved.quotient_spatial,
    ``Null.gauge_order, ``Null.Truncation.layered, ``Null.finite_order,
    ``Null.finite_packet, ``Null.finite_differences, ``Null.shift_finite,
    ``Arc.Far.interior_growth, ``Arc.Far.uniform_project, ``Arc.Far.Spectrum.uniform,
    ``Report.Profile.near_product, ``Rigidity.Curve.index_tests,
    ``Rigidity.Velocity.helly_groups_space, ``Rigidity.Velocity.Ball.all_scales_affine,
    ``Rigidity.Velocity.Ball.finite_log_scales, ``Rigidity.Velocity.Ball.pair_scales,
    ``Rigidity.Velocity.Ball.center_rates,
    ``Rigidity.Velocity.Circuit.threshold_rates, ``Rigidity.Velocity.Circuit.ThresholdCurrent.criterion,
    ``Rigidity.Velocity.Circuit.smooth_sum, ``Rigidity.Velocity.Circuit.octave_bound,
    ``Rigidity.Velocity.Grove.vector_field, ``Rigidity.WeakPrimitive.along,
    ``Rigidity.WeakPrimitive.chord, ``Rigidity.Chain.WeakLocal.center_one,
    ``Rigidity.Chain.WeakPrinciple.from_euclidean]
  for decl in decls do
    unless (env.find? decl).any (·.isTheorem) do
      throwError "Unexpected declaration {decl}"
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    IO.println s!"OK {decl} {axioms}"
  IO.println s!"Confirmed {env.allImportedModuleNames.size} imports and {decls.size} declarations."


