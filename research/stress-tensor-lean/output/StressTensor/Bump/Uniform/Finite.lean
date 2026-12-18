module

public import StressTensor.Bump.Uniform.Main
public import StressTensor.Template

/-! Finite weighted sums of tensor samples have order zero. Locations,
weights, and the support set may vary with the index of the reading. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump.Uniform

open QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {α : Type*} {K : Set (Point 2)} {S : Reading}

def sampleSum (D : Finset α) (x : α → Point 2) (W : α → Tensor) (H : Window) : ℝ :=
  ∑ u ∈ D, contract (W u) (H (x u))

theorem sample_linear (D : Finset α) (x : α → Point 2) (W : α → Tensor) :
    Mollifier.Linear (sampleSum D x W) := by
  intro H G _ _ c
  rw [sampleSum, sampleSum, sampleSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [contract_comm, contract_sub_left, contract_smul_left,
    contract_comm (H _), contract_comm (G _)]

theorem sample_order (D : Finset α) (x : α → Point 2) (W : α → Tensor) (K : Set (Point 2)) :
    Mollifier.Order (sampleSum D x W) K 0 := by
  refine ⟨∑ u ∈ D, ∑ i, ∑ j, |W u i j|, by positivity, ?_⟩
  intro H _ _ b _ hb
  rw [sampleSum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [contract, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb i j 0 le_rfl (x u)

/-- The finite formula only needs to hold for tests on this support. -/
theorem of_samples (D : Finset α) (x : α → Point 2) (W : α → Tensor)
    (he : ∀ H, IsTensorTest H → tsupport H ⊆ K → S H = sampleSum D x W H) :
    LocalLinear S K ∧ Mollifier.Order S K 0 := by
  constructor
  · intro H G hH hG h1 h2 c
    rw [he _ (Mollifier.test_sub hH hG c) (Mollifier.support_sub h1 h2 c), he H hH h1,
      he G hG h2]
    exact sample_linear D x W H G hH hG c
  · obtain ⟨C, hC, h⟩ := sample_order D x W K
    exact ⟨C, hC, fun H hH hs b hb hj => (congrArg abs (he H hH hs)).trans_le
      (h H hH hs b hb hj)⟩

end StressTensor.Bump.Uniform
end
