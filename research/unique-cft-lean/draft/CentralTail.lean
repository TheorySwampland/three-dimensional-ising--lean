import UniqueCFT.Model.Report.Profile.OuterBound
import UniqueCFT.Model.Report.Null.PairTail
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean UniqueCFT in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  for m in modules do
    let path := m.toString.splitOn "."
    if path.contains "Reference" || path.contains "Challenge" then
      throwError "Unexpected import {m}"
  let selected : Array Name := #[
    ``Report.Arc.Far.uniform_exponent,
    ``Report.Arc.Far.tail_gauge,
    ``Report.Arc.Far.tail_family,
    ``Report.Arc.Far.Tail.multi,
    ``Report.Profile.many_tail,
    ``Rigidity.Profile.remote_power,
    ``Rigidity.Profile.Scheme.remote,
    ``Report.Profile.many_remote,
    ``Report.Null.LevelFamily.marked_decay,
    ``Report.Profile.outer_bound_above,
    ``Report.Profile.outer_bound,
    ``Report.Profile.marked_tail_of_scheme,
    ``Report.Null.LevelFamily.pair_fourth,
    ``Report.Null.LevelFamily.pair_tail]
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in selected do
    unless (env.find? n).any (·.isTheorem) do throwError "No theorem {n}"
    for ax in (← collectAxioms n) do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
  IO.println s!"Checked {selected.size} theorems across {modules.size} imports."
#print axioms UniqueCFT.Report.Profile.outer_bound
#print axioms UniqueCFT.Report.Null.LevelFamily.pair_tail
