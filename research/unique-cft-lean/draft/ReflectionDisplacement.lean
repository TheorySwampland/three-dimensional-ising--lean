import UniqueCFT.Conformal.Pressure.Displacement
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT.Entropy.Pressure

#print axioms shift_le
#print axioms shift_vanish
#print axioms cost_average_tendsto

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if (m.toString.splitOn ".").any (fun s => s == "Reference" || s == "Challenge") then
      throwError "Unexpected reference or challenge module {m}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let decls := #[``Displacement.loss_expand, ``Displacement.cross_deficit,
    ``Displacement.cross_limit, ``cost_average_tendsto, ``shift_le, ``shift_vanish]
  for decl in decls do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  IO.println s!"Verified {decls.size} declarations and {env.allImportedModuleNames.size} imports."
