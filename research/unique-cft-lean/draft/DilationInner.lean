import UniqueCFT.Lattice.Inner.Saturation.Radius
import UniqueCFT.Lattice.Inner.Saturation.Lift
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Inner.Saturation
open UniqueCFT.Selection UniqueCFT.ContactTransfer

open Lean in
set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "unexpected import {m}"
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``timeMeasure.probability, ``timeMeasure.ae_exp_iff,
      ``InteriorLower.transfer, ``measurable_cutContact, ``WindowTrials.masked_interval,
      ``WindowTrials.masked_time, ``dyadic_large, ``dyadic_total, ``LowerContact.extract_table,
      ``LowerContact.fatou, ``relativeCut_identify, ``maskedSlope_eq,
      ``WindowTrials.masked_fatou, ``WindowTrials.masked_difference, ``NetBudget.unit_le,
      ``LowerContact.extract_tails, ``LowerContact.saturated,  ``WindowTrials.masked_saturated,
      ``Saturated.restore_of_polygon, ``Saturated.shift, ``Restored.shift,
      ``WindowTrials.restore_readings, ``WindowTrials.restore_shifted, ``Restored.compact_excess,
      ``Restored.compact_contact, ``Restored.extract_radius] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless permitted.contains ax do
        throwError "unexpected axiom {ax} in {name}"
    IO.println s!"{name}: {axioms}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports."

