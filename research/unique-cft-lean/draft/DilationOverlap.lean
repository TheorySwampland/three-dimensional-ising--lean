import UniqueCFT.Lattice.Overlap.Tail
import UniqueCFT.Lattice.Overlap.Profile
import UniqueCFT.Lattice.Overlap.Sampling
import UniqueCFT.Observation.Overlap.Regular
import UniqueCFT.Observation.Overlap.Congruence
import UniqueCFT.Observation.Overlap.Volume
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT.Overlap UniqueCFT.Observation UniqueCFT.Observation.Collision

#check collision_estimate
#check small_window_rows
#check sliding_dose_envelope
#check DoseBound.windows
#check exists_grid_windows
#check GridWindows.dyadic
#check GridWindows.boundary_cutoff
#check CommonCell.interactionRange
#check CellSupport.dose
#check Gibbs.WindowBound.terminal_moments

open Lean in
set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "unexpected import {m}"
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``abs_product_expectation, ``collision_estimate, ``small_window,
      ``small_window_rows, ``sliding_dose_envelope, ``gridSignal_mean_bound,
      ``GridEnvelope.boundary, ``tendsto_power_boundary, ``tendsto_zero_of_boundaryCost,
      ``truncation_error, ``Gibbs.WindowBound.terminal_moments, ``moments_of_grid_arrays,
      ``exists_grid_windows, ``GridWindows.dyadic, ``exists_grid_means,
      ``GridWindows.boundary_cutoff, ``CellSupport.dose, ``CommonCell.interactionRange,
      ``Signals.terms_regular_of_bounded, ``Geometry.Windows.congr,
      ``evenSite_shift, ``evenSite_distance, ``volume_bound_of_diameter] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless permitted.contains ax do
        throwError "unexpected axiom {ax} in {name}"
    IO.println s!"{name}: {axioms}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports."

