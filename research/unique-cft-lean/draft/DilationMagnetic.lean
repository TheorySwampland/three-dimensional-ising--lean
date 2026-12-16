import UniqueCFT.Conformal.Magnetic.LawWords
import UniqueCFT.Conformal.Magnetic.LawOrdered
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open UniqueCFT.Magnetic

open Lean in
set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if m == `Reference || (m.toString.splitOn ".").contains "Challenge" then
      throwError "unexpected import {m}"
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``mixedMoment_eq_kernel, ``compact_dilateTest, ``compact_moment_dilation,
      ``law_of_kernel, ``scale_of_kernel, ``scale_of_germ, ``scale_of_even_ordered,
      ``scale_of_time_ordered, ``kernel_ratio_of_germ, ``law_rescale_of_germ, ``law_eq_of_germ,
      ``WordRatio.ordered, ``law_rescale_of_words, ``law_eq_of_words] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless permitted.contains ax do
        throwError "unexpected axiom {ax} in {name}"
    IO.println s!"{name}: {axioms}"
  IO.println s!"Verified {env.allImportedModuleNames.size} imports."

#check UniqueCFT.Magnetic.scale_of_time_ordered

