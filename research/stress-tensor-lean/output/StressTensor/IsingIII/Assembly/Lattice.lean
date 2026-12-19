module

public import StressTensor
public import StressTensor.IsingIII.TTT.Wick.Coefficient
import StressTensor.IsingIII.TTT.Wick.Decomposition
import StressTensor.IsingIII.Moving.Identity
import UniqueCFT.Model.UniqueLimit

/-! A single positive calibration determines the separated lattice readings
and the normalization of the two Wick weights. -/

@[expose] public section
namespace StressTensor.IsingIII.Assembly

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

#check @UniqueCFT.unique_cft_limit
#check @StressTensor.lattice_realization
#check @Moving.identity_of_stress
#check @ThreePoint.Wick.Decomposition.stress_wick_decomposition

/-- Choose the full magnetic limit before constructing any stress fields. -/
theorem magnetic_limit (ν : CriticalState) :
    ∃ (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ),
      IsMagneticCFTLimit ν z μ R Δ :=
  UniqueCFT.unique_cft_limit ν

/-- Calibration uniqueness compares separated values only. The Wick weights
use exactly the coefficient and kernel of this lattice insertion. -/
structure LatticeWitness (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (Δ : ℝ) (ℓ : ℝ × ℝ) (T : StressInsertion) (C : ℝ) : Prop where
  units : 0 < ℓ.1 ∧ 0 < ℓ.2
  positive : 0 < C
  stress : IsStressEnergyTensor ν z μ Δ ℓ T C
  identifies : ∀ {r : ℝ × ℝ} {U : StressInsertion} {B : ℝ},
    (0 < r.1 ∧ 0 < r.2) → IsStressEnergyTensor ν z μ Δ r U B →
    ℓ = r ∧ C = B ∧ ∀ {k m : ℕ} (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
      ∀ A, T.kernel k m x y A = U.kernel k m x y A
  wick : ∃! d : ℝ × ℝ, d.1 + d.2 = 32 * Real.pi ^ 2 * C / 3 ∧
    TTT.Wick.HasExpansion (ThreePoint.ofMixed T.kernel) d

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

theorem lattice_of_stress (h : IsMagneticCFTLimit ν z μ R Δ)
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    LatticeWitness ν z μ Δ ℓ T C where
  units := hℓ
  positive := hC
  stress := hT
  identifies hr hU := Moving.identity_of_stress h hℓ hr hT hU
  wick := ThreePoint.Wick.Decomposition.stress_wick_decomposition
    ν z μ R Δ h ℓ hℓ.1 hℓ.2 T C hC hT

theorem lattice (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃! ℓ : ℝ × ℝ, ∃ (T : StressInsertion) (C : ℝ), LatticeWitness ν z μ Δ ℓ T C := by
  obtain ⟨ℓ, ⟨hD, hF, T, C, hC, hT⟩, hu⟩ := StressTensor.lattice_realization h
  refine ⟨ℓ, ⟨T, C, lattice_of_stress h ⟨hD, hF⟩ hC hT⟩, ?_⟩
  rintro r ⟨U, B, hU⟩
  exact hu r ⟨hU.units.1, hU.units.2, U, B, hU.positive, hU.stress⟩

#check @magnetic_limit
#print axioms magnetic_limit
#check @lattice_of_stress
#print axioms lattice_of_stress
#check @lattice
#print axioms lattice

end StressTensor.IsingIII.Assembly
