module

public import StressTensor.Affine.Exchange.Decay
public import StressTensor.Affine.Exchange.Full
public import StressTensor.Affine.Locality.Estimate
public import StressTensor.Affine.Bound

/-! Finite-window comparison of the two actual affine stress grids.
All Gaussian masks, both priority orders, the truncation radii and the
signed exterior cylinder refer to the given critical lattice law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable (ν : CriticalState) (A : Tensor)

theorem frames : FrameBound ν A :=
  frame_bound (fun _ hα => Locality.estimates ν A hα (by norm_num))

theorem localized : Localized ν A := (frames ν A).localized

theorem compare_full {ρ : RealTest}
    (hi : ∀ z ∈ tsupport (ρ : Point 2 → ℝ), ‖z‖ < 1/8) :
    ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧ FullComparison ν ρ A η κ := by
  have h := Locality.raw_estimate ν A one_pos one_pos
  exact full_comparison hi (h.rough le_rfl le_rfl ρ) (localized ν A)

theorem compare_cut {ρ : RealTest}
    (hi : ∀ z ∈ tsupport (ρ : Point 2 → ℝ), ‖z‖ < 1/8) :
    ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧ CutComparison ν ρ A η κ := by
  have h := Locality.raw_estimate ν A one_pos one_pos
  obtain ⟨η,κ,hη,hκ,hc⟩ := compare_full ν A hi
  exact ⟨η,κ,hη,hκ,cut_comparison (h.cropMoment le_rfl le_rfl).crop hc⟩

end StressTensor.Affine.Exchange
end
