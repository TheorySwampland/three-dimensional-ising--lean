import UniqueCFT.Lattice.TwoPoint.Full
import UniqueCFT.Model.SpinExponent
import UniqueCFT.Limit.DilationUnit
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT UniqueCFT.TwoPoint

#check scaling_limit_has_dimension
#check tendsto_lattice_two_point
#check full_spin_asymptotics
#check spin_power_asymptotic
#check unique_anomalous_dimension

open Lean in
set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "unexpected import {m}"
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``full_weak_limit_has_dimension, ``scaling_limit_has_dimension,
      ``tendsto_lattice_two_point, ``locally_uniform_two_point, ``UniqueCFT.TwoPoint.radial_tendsto_zero,
      ``strict_dimension_bounds, ``full_spin_asymptotics, ``spin_power_asymptotic,
      ``spin_exponent_unique, ``unique_anomalous_dimension] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless permitted.contains ax do
        throwError "unexpected axiom {ax} in {name}"
    IO.println s!"{name}: {axioms}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports."

