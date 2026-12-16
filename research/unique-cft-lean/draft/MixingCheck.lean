import UniqueCFT.Lattice.Mixing.Crossing
import UniqueCFT.Lattice.Mixing.Narrow
import UniqueCFT.Lattice.Mixing.ShortShell
import UniqueCFT.Lattice.Mixing.GermBulk
import UniqueCFT.Lattice.Mixing.Germ
import UniqueCFT.Lattice.Mixing.GermVolume
import UniqueCFT.Lattice.Mixing.Physical
import UniqueCFT.Lattice.Mixing.Unrestricted
import UniqueCFT.Lattice.Even.Sample.Separated
import UniqueCFT.Analysis.Modular.Gaussian.Orbit
import UniqueCFT.Conformal.ObservationBoundBoxLimit
import UniqueCFT.Conformal.ObservationBoundBoxLog
import UniqueCFT.Entropy.Purification.Information
import UniqueCFT.Entropy.Purification.Split
import UniqueCFT.Entropy.FiniteChain.Chain
import UniqueCFT.Entropy.Pulse.AffineMatch
import UniqueCFT.Entropy.Pulse.Passage
import UniqueCFT.Entropy.Pulse.Deformation
import UniqueCFT.Conformal.Pressure.Many
import UniqueCFT.Conformal.Pressure.Patch
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut count := 0
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  let family := #["UniqueCFT.Analysis.Odds", "UniqueCFT.Lattice.Mixing.",
    "UniqueCFT.Lattice.Even.Sample.", "UniqueCFT.Analysis.Modular.Gaussian.",
    "UniqueCFT.Conformal.ObservationBoundBox", "UniqueCFT.Observation.CellLaw",
    "UniqueCFT.Entropy.Purification.", "UniqueCFT.Entropy.FiniteChain.",
    "UniqueCFT.Entropy.Pulse.", "UniqueCFT.Conformal.Pressure."]
  for modName in env.allImportedModuleNames, data in env.header.moduleData do
    let components := modName.toString.splitOn "."
    if components.contains "Reference" || components.contains "Challenge" then
      throwError "Unexpected input {modName}"
    if family.any (fun key => modName.toString.startsWith key) then
      count := count + 1
      for decl in data.constNames do
        if let some info := env.find? decl then
          if info.isAxiom then
            throwError "Unexpected axiom {decl} in {modName}"
          if info.isTheorem then
            checked := checked + 1
            for ax in (← collectAxioms decl) do
              unless permitted.contains ax do
                throwError "Unexpected axiom {ax} in {decl}"
  IO.println s!"Checked {checked} theorem declarations in {count} imported modules."
