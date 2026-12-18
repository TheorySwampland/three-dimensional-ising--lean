import StressTensor.Construction.Main
import StressTensor.Ward.Response
import StressTensor.Native.Rational.Limit.Combine
import StressTensor.Comparator.Measurement
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open Lean

example (ν : CriticalState) (z : ℝ → NormalizationFactor) (μ : FieldLaw)
    (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (he : StressTensor.Native.Rational.Limit.FixedCosine ν z) :
    ∃! ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ ℓ T C :=
  StressTensor.Construction.realization h
    (StressTensor.Native.Rational.Limit.of_frames h he) (StressTensor.Ward.displacement h)

set_option maxHeartbeats 180000000 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut own := 0
  for modName in modules, data in env.header.moduleData do
    let parts := modName.toString.splitOn "."
    if parts.contains "Challenge" || parts.contains "Reference" then
      throwError "Forbidden import {modName}"
    unless modName.getRoot == `StressTensor do continue
    own := own + 1
    for n in data.constNames do
      if let some info := env.find? n then
        if info.isAxiom then throwError "Axiom {n} in {modName}"
        if info.isTheorem then
          count := count + 1
          for ax in (← collectAxioms n) do
            unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
  IO.println s!"Checked {count} local theorem declarations in {own} stress modules of {modules.size} total imports."
  for n in #[``StressTensor.Construction.realization, ``StressTensor.Ward.displacement,
      ``StressTensor.Native.Rational.Limit.of_frames, ``tendsto_lattice_stress_coefficient] do
    IO.println s!"{n}  {← collectAxioms n}"
