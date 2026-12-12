import PositiveFourth.Projection
import Lean.Elab.Command

/-! Inspect the solution environment, never loading the reference theorem modules. -/

open Lean

set_option maxHeartbeats 2000000 in
run_cmd do
  let modules := (← getEnv).allImportedModuleNames
  let matching (stem : String) := modules.filter fun m =>
    m.toString == stem || m.toString.startsWith (stem ++ ".")
  for stem in ["PositiveFourth", "NonGaussianQFT", "NonzeroQFT", "ConstructiveQFT"] do
    IO.println s!"{stem} modules = {(matching stem).size}"
  for m in matching "ConstructiveQFT" do
    IO.println m
    unless m.toString.startsWith "ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation." ||
        m.toString.startsWith "ConstructiveQFT.OsterwalderSchraderAxiom." do
      throwError "unexpected reference import {m}"
  for m in modules do
    if m.toString.endsWith ".Challenge" then
      throwError "unexpected challenge import {m}"
  IO.println "No Challenge or auxiliary statement imported."
