import StressTensor.Comparator
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Verify the solution alone. Both statements are printed in full.
Check every visible local theorem, every project axiom and all imports.
The expected theorem types are additionally elaborated in this file. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Lean QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

#check @exists_stress_energy_tensor
#check @tendsto_lattice_stress_coefficient
#print axioms exists_stress_energy_tensor
#print axioms tendsto_lattice_stress_coefficient

example (ν : CriticalState) (z : ℝ → NormalizationFactor) (μ : FieldLaw)
    (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃! ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ ℓ T C :=
  exists_stress_energy_tensor ν z μ R Δ h

example (ν : CriticalState) (z : ℝ → NormalizationFactor) (μ : FieldLaw)
    (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion)
    (C : ℝ) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    (∀ᶠ n in atTop, 0 < axialSpinCorrelation ν n ∧ 0 < axialSpinCorrelation ν (2*n) ∧
      0 < shearCorrelation ν n ∧ shearSpinCorrelation ν n ≠ 0) ∧
    Tendsto (latticeDimension ν) atTop (𝓝 Δ) ∧
    Tendsto (latticeStressCoefficient ν) atTop (𝓝 C) :=
  tendsto_lattice_stress_coefficient ν z μ R Δ h ℓ hD hF T C hC hT

-- Exercise both interfaces on the very same witnesses. The coefficient
-- in the measurement conclusion is the witness of the TT formula.
example (ν : CriticalState) (z : ℝ → NormalizationFactor) (μ : FieldLaw)
    (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃! ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ ℓ T C ∧
        (∀ᶠ n in atTop, 0 < axialSpinCorrelation ν n ∧ 0 < axialSpinCorrelation ν (2*n) ∧
          0 < shearCorrelation ν n ∧ shearSpinCorrelation ν n ≠ 0) ∧
        Tendsto (latticeDimension ν) atTop (𝓝 Δ) ∧
        Tendsto (latticeStressCoefficient ν) atTop (𝓝 C) := by
  obtain ⟨ℓ,⟨hD,hF,T,C,hC,hT⟩,hu⟩ := exists_stress_energy_tensor ν z μ R Δ h
  refine ⟨ℓ, ⟨hD,hF,T,C,hC,hT,
    tendsto_lattice_stress_coefficient ν z μ R Δ h ℓ hD hF T C hC hT⟩, ?_⟩
  rintro r ⟨hd,hf,U,K,hK,hU,_⟩
  exact hu r ⟨hd,hf,U,K,hK,hU⟩

set_option maxHeartbeats 240000000 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  if env.contains `QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.exists_unique_cft_limit then
    throwError "The solution loaded the independent magnetic limit challenge declaration"
  let mut count := 0
  let mut own := 0
  for modName in modules, data in env.header.moduleData do
    let parts := modName.toString.splitOn "."
    if parts.contains "Challenge" || parts.contains "Reference" then
      throwError "Forbidden import {modName}"
    if modName.getRoot == `QFTModel || modName.getRoot == `QFTInfra then
      IO.println s!"QFT input  {modName}"
    unless modName.getRoot == `StressTensor do continue
    own := own + 1
    if parts.contains "Verify" || parts.contains "Audit" then
      throwError "Audit file imported by solution {modName}"
    for n in data.constNames do
      if let some info := env.find? n then
        if info.isAxiom then throwError "Axiom {n} in {modName}"
        if info.isTheorem then
          count := count + 1
          for ax in (← collectAxioms n) do
            unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
  IO.println s!"Checked {count} visible local theorem declarations in {own} stress modules of {modules.size} total imports."
  IO.println "No challenge, reference, or side audit imports."
  for (n,expected) in #[(``exists_stress_energy_tensor,`StressTensor.Comparator.Lattice),
      (``tendsto_lattice_stress_coefficient,`StressTensor.Comparator.Measurement)] do
    let some info := env.find? n | throwError "Missing {n}"
    unless info.isTheorem do throwError "Unexpected declaration kind {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing source for {n}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == expected do throwError "Wrong module {actual} for {n}"
    let axs ← collectAxioms n
    for ax in axs do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
    IO.println s!"{n}  {actual}  {axs}"
