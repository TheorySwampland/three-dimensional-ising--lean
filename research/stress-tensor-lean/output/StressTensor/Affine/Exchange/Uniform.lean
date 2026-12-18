module

public import StressTensor.Affine.Exchange.Main

/-! The comparison exponents can be chosen before the test window and
the affine matrix. Constants in the estimate may depend on both. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

theorem uniform (ν : CriticalState) :
    ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧ ∀ (A : Tensor) (ρ : RealTest),
      (∀ z ∈ tsupport (ρ : Point 2 → ℝ), ‖z‖ < 1/8) → FullComparison ν ρ A η κ := by
  obtain ⟨b,K,p,gain⟩ := exists_gain ν
  obtain ⟨η,κ,hη,hκ,hj⟩ := Translation.uniform_displacement ν
  refine ⟨p-1,min η (κ/4),sub_pos.mpr gain.exponent,lt_min hη (by positivity),?_⟩
  intro A ρ hi
  obtain ⟨J,hJ,hm⟩ := hj A
  have h := Locality.raw_estimate ν A one_pos one_pos
  exact comparison_at (η := η) (κ := κ) gain hJ hm hi
    (h.rough le_rfl le_rfl ρ) (localized ν A)

theorem uniform_cut (ν : CriticalState) :
    ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧ ∀ (A : Tensor) (ρ : RealTest),
      (∀ z ∈ tsupport (ρ : Point 2 → ℝ), ‖z‖ < 1/8) → CutComparison ν ρ A η κ := by
  obtain ⟨η,κ,hη,hκ,h⟩ := uniform ν
  refine ⟨η,κ,hη,hκ,?_⟩
  intro A ρ hi
  have hcrop := Locality.raw_estimate ν A one_pos one_pos
  exact cut_comparison (hcrop.cropMoment le_rfl le_rfl).crop (h A ρ hi)

end StressTensor.Affine.Exchange
end
