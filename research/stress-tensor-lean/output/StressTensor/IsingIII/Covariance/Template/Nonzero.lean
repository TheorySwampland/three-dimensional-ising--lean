module

public import StressTensor.IsingIII.Covariance.Template.Change
public import StressTensor.IsingIII.Covariance.Template.Upper.Decay
import StressTensor.IsingIII.Covariance.Template.Average.Positive
import StressTensor.IsingIII.Covariance.Template.Direction

/-! The moving stress law forces a detectable microscopic spin change.
All constants and patterns may depend on the fixed tensor. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open StressTensor.Conservation (stf stf_symm stf_trace)
open StressTensor.IsingIII.Fluctuation (toggle)

variable {ν : CriticalState} {B : SpinConfiguration → Site → Tensor} {r : ℕ}
    {C : ℝ} {A : Tensor} {H : Point 2 → Tensor}

/-- A nonzero traceless part gives a strictly positive coefficient
along an eigendirection, excluding sixth order averaged decay. -/
theorem not_decay (hB : IsFixed ν B r) (hm : HasMoving ν B C) (hC : 0 < C)
    (hne : stf A ≠ 0) : ¬ Average.Decay 6 (pair ν B A A) := by
  obtain ⟨y, hy, hp⟩ := positive_direction (stf_symm A) hne
  have he : pair ν B A A = pair ν B (stf A) (stf A) := by
    funext x
    simp only [pair, Upper.contract_stf hB]
  rw [he]
  exact Average.not_decay hy
    (mul_pos (div_pos hC (pow_pos (UniqueCFT.radius_pos_of_ne y hy) 6)) hp)
    (hm y hy _ _ (stf_symm A) (stf_trace A) (stf_symm A) (stf_trace A))

/-- The total change is computed on the original finite stencil. Its
nonvanishing follows from the two-point law alone within this class. -/
theorem exists_change (hB : IsFixed ν B r) (hm : HasMoving ν B C) (hC : 0 < C)
    (hne : stf A ≠ 0) :
    ∃ σ, (∑ x ∈ box r, (contract (B σ x) A - contract (B (toggle {0} σ) x) A)) ≠ 0 := by
  by_contra! hz
  exact not_decay hB hm hC hne (decay_of_no_change hB hz)

theorem stf_ne_of_shear (hA : A.IsSymm) (hs : A ≠ (A.trace / 3) • (1 : Tensor)) :
    stf A ≠ 0 := by
  rw [stf, hA.eq, ← two_smul ℝ A, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    one_smul, neg_smul, Ne, add_neg_eq_zero]
  exact hs

theorem test_change (hB : IsFixed ν B r) (hm : HasMoving ν B C) (hC : 0 < C)
    (hH : IsTensorTest H) (hs : HasShear H) :
    ∃ (u : Point 2) (σ : SpinConfiguration), (∑ x ∈ box r,
      (contract (B σ x) (H u) - contract (B (toggle {0} σ) x) (H u))) ≠ 0 := by
  obtain ⟨u, hu⟩ := hs
  exact ⟨u, exists_change hB hm hC (stf_ne_of_shear (hH.2.1 u) hu)⟩

end StressTensor.IsingIII.Covariance.Template
end
