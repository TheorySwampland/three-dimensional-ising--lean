module

public import StressTensor.Affine.Posterior.Basic
public import StressTensor.Affine.Amplified.Mask

/-! Each of the true and model signals may independently vanish on any
subset. Complementary masks are realized as amplitudes on the same D. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open ConstructiveQFT.Model.Ising3D.ScalingLimit Amplified
open UniqueCFT.Observation.Mixture

variable {D : Finset Site} (B T : Finset ↥D) (b : Site → ℝ)

theorem complement_signal (ω : State D) :
    select B 0 (signal D b ω) = signal D (mask Bᶜ b) ω := by
  rw [← select_signal]
  ext i
  by_cases h : i ∈ B <;> simp [select_apply, h]

theorem patch_support (s : ℕ) (l : ℝ) (x : Site) (i : Site)
    (h : mask (Norm.patch D s l x) b i ≠ 0) :
    (latticeRadius (i - x) : ℝ) ≤ 1 * (l * s) := by
  have hi : i ∈ (Norm.patch D s l x).image Subtype.val := by
    exact by_contra fun e => h (by rw [mask, ite_eq_right e])
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  rw [one_mul]
  exact (Finset.mem_filter.mp hj).2

theorem mask_le {c : ℝ} (h : ∀ i, b i ^ 2 ≤ c) (i : Site) :
    mask B b i ^ 2 ≤ c := (mask_sq_le B b i).trans (h i)

end StressTensor.Affine.Posterior
end
