import UniqueCFT.Analysis.Abel.HalfLine
import UniqueCFT.Analysis.Abel.Inversion
import UniqueCFT.Analysis.Modular.Contour.Window
import UniqueCFT.Conformal.LowOrderPatch
import UniqueCFT.Conformal.LowOrderSmeared
import UniqueCFT.Conformal.Modular.Table.Dual
import UniqueCFT.Conformal.Modular.Table.RailTests
import UniqueCFT.Conformal.Modular.Table.RailWindow
import UniqueCFT.Conformal.Modular.Table.Spike.Result
import UniqueCFT.Conformal.Modular.Table.Tile.Cone
import UniqueCFT.Entropy.Cocycle.Time
import UniqueCFT.Entropy.Inner.Rectangle.Pin.Initial
import UniqueCFT.Entropy.Inner.Rectangle.Pin.Prior
import UniqueCFT.Field.PlaneRemovalCylinder
import UniqueCFT.Field.RadialPositive
import UniqueCFT.Lattice.Narrow.Affine
import UniqueCFT.Lattice.Narrow.Bulk
import UniqueCFT.Lattice.Narrow.Event
import UniqueCFT.Lattice.Narrow.GermPrediction
import UniqueCFT.Lattice.Narrow.GermSeparation
import UniqueCFT.Lattice.Narrow.Split
import UniqueCFT.Lattice.Partition.Plane
import UniqueCFT.Lattice.Pinned.ShellScalar
import UniqueCFT.Observation.TilingIndex
import UniqueCFT.Observation.TilingSubgrid
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Check every theorem in the selected module families, including helpers. -/

set_option maxHeartbeats 2000000 in
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #["Analysis.Abel.", "Conformal.LowOrder", "Field.Parity", "Field.TwoPoint",
    "Field.Radial", "Entropy.Partition.", "Lattice.Partition.", "Lattice.Pinned.ShellScalar",
    "Lattice.Narrow.", "Analysis.Modular.Contour.", "Entropy.Cocycle.", "Observation.Tiling",
    "Conformal.Modular.Table.", "Geometry.RayCut.", "Field.PlaneRemoval",
    "Entropy.Inner.Rectangle.Pin."]
  let mut count := 0
  let mut results := 0
  for m in modules, data in env.header.moduleData do
    let path := m.toString.splitOn "."
    if path.contains "Reference" || path.contains "Challenge" then
      throwError "Unexpected reference import {m}"
    unless roots.any (fun s => m.toString.startsWith ("UniqueCFT." ++ s)) do continue
    count := count + 1
    for name in data.constNames do
      let some decl := env.find? name | continue
      if decl.isAxiom then throwError "Unexpected axiom {name} in {m}"
      if decl.isTheorem then
        results := results + 1
        for ax in ← collectAxioms name do
          unless permitted.contains ax do throwError "Unexpected axiom {ax} in {name}"
  IO.println s!"Verified {results} theorem declarations in {count} modules and scanned {modules.size} imports."
