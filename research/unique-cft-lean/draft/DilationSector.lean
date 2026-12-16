import UniqueCFT.Conformal.Sector.Transfer.Probe
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT UniqueCFT.Geometry.Cone UniqueCFT.Geometry.Sector.Transfer
open UniqueCFT.Diamond.Future UniqueCFT.Entropy.Sector UniqueCFT.Modular.Sector

open Lean in
set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "unexpected import {m}"
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``Angular.stack_double, ``Angular.stack_oscillation, ``Angular.shift_equal_mean,
      ``ProfilePair.equalMean, ``EqualMean.tilt_limit, ``HasCap.of_heights, ``AngularComparison.hasCap,
      ``ProbeComparison.completed, ``extension, ``profile_pair, ``Panel.first, ``Panel.second,
      ``Panel.swap, ``Panel.both_gain, ``clipped_of_exhaustion,
      ``AllCorners.scalar, ``AllCorners.frame, ``two_disk_gain, ``clipped_disk,
      ``angularComparison, ``PhysicalEnds.completed] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless permitted.contains ax do
        throwError "unexpected axiom {ax} in {name}"
    IO.println s!"{name}: {axioms}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports."


