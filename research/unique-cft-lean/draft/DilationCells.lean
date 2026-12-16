import UniqueCFT.Lattice.Overlap.Localized.Tail
import UniqueCFT.Conformal.ObservationBoundCellPatch
import UniqueCFT.Conformal.ObservationBoundCellExterior
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT.Overlap UniqueCFT.Observation.Spin UniqueCFT.Observation.Deformation

open Lean in
set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "unexpected import {m}"
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``SiteDose.active, ``LocalCells.siteDose, ``exists_local_means,
      ``exists_local_pair_control, ``DoseBound.local_windows, ``LocalWindows.boundary_cutoff,
      ``CellVectors.range, ``CellVectors.dose, ``SignalVectors.cells,
      ``AlignedGrid.ChartBounds.cells, ``patchProfile_scaled, ``CellBound.reports,
      ``RegularStage.localCells, ``PatchStep.cells, ``PatchStep.localReports] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless permitted.contains ax do
        throwError "unexpected axiom {ax} in {name}"
    IO.println s!"{name}: {axioms}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports."

