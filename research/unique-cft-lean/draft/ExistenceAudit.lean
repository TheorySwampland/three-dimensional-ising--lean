import UniqueCFT.Comparator.Existence
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

#print axioms UniqueCFT.exists_conformal_tangent
#print axioms exists_conformal_qft_limit
#print axioms exists_scale_covariant_qft_limit

open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  let mods := env.allImportedModuleNames
  let mut n := 0
  for m in mods, data in env.header.moduleData do
    let parts := m.toString.splitOn "."
    if parts.contains "Challenge" || parts.contains "Reference" then
      throwError "Forbidden input {m}"
    if m.getRoot == `UniqueCFT then
      for name in data.constNames do
        if let some d := env.find? name then
          if d.isAxiom then throwError "Local axiom {name}"
          if d.isTheorem then
            n := n+1
            for a in (← collectAxioms name) do
              unless permitted.contains a do throwError "Unpermitted axiom {a} in {name}"
  IO.println s!"Audited {n} local theorems in {(mods.filter (·.getRoot == `UniqueCFT)).size} project modules and {mods.size} total imports."
