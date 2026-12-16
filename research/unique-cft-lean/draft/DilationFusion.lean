import UniqueCFT.Lattice.Fusion.Leg.Box
import UniqueCFT.Lattice.Fusion.Leg.Uniform
import UniqueCFT.Lattice.Fusion.Separation
import UniqueCFT.Lattice.Fusion.Leg.Mass
import UniqueCFT.Lattice.Fusion.Leg.Cosh
import UniqueCFT.Lattice.Fusion.Leg.Mirror
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT.Fusion

open Lean in
set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "unexpected import {m}"
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``relative_leg, ``spin_pos, ``reverse_leg, ``dose_nonneg, ``dose_out, ``dose_linear,
      ``window_dose, ``window_cosh_all, ``shell_average, ``evenShell_even, ``evenShell_nonempty,
      ``evenShell_distance, ``evenShell_average, ``tendsto_atSite_corr, ``atSite_corr_le,
      ``DensityGap.shrink, ``leg_gap, ``eventually_placement, ``eventually_density_shrink,
      ``eventually_far, ``exists_leg_bounds, ``mirror_walk, ``response_mirror_step,
      ``response_at_origin, ``sinhLeg_mirror, ``LegBounds.mono, ``window_box_dose] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless permitted.contains ax do
        throwError "unexpected axiom {ax} in {name}"
    IO.println s!"{name}: {axioms}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports."

