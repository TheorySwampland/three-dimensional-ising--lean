module

public import StressTensor.IsingIII.Covariance.Subtraction
import UniqueCFT.Conformal.Deformation.Basic
import UniqueCFT.Analysis.HarmonicProfile
import StressTensor.IsingIII.Covariance.Scalar.Laplace

/-! The even plane wave with the constant and quadratic terms removed
satisfies the two bounds for local subtraction, at every momentum. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

/-- The real plane wave with its degree-zero and degree-two terms removed. -/
def wave (k x : Point 2) : ℝ := Real.cos (k ⬝ᵥ x) - 1 + (k ⬝ᵥ x) ^ 2 / 2

theorem continuous_wave (k : Point 2) : Continuous (wave k) := by
  unfold wave dotProduct
  fun_prop

theorem wave_site (k : Point 2) (a : ℝ) (y : Site) :
    wave k (latticePoint a y) =
      Real.cos (a * (k ⬝ᵥ latticePoint 1 y)) - 1 + (a * (k ⬝ᵥ latticePoint 1 y)) ^ 2 / 2 := by
  have he : latticePoint a y = a • latticePoint 1 y := by ext; simp [latticePoint]
  rw [wave, he, dotProduct_smul, smul_eq_mul]

theorem cosine_bounds (t : ℝ) :
    |Real.cos t - 1 + t ^ 2 / 2| ≤ |t| ^ 4 ∧ |Real.cos t - 1 + t ^ 2 / 2| ≤ |t| ^ 2 := by
  have h₂ : |Real.cos t - 1 + t ^ 2 / 2| ≤ |t| ^ 2 := by
    rw [abs_of_nonneg (Scalar.cosine_nonneg _), sq_abs]
    linarith only [Real.cos_le_one t, sq_nonneg t]
  refine ⟨?_, h₂⟩
  rcases le_total |t| 1 with h | h
  · rw [show Real.cos t - 1 + t ^ 2 / 2 = Real.cos t - (1 - t ^ 2 / 2) by ring]
    exact (Real.cos_bound h).trans (mul_le_of_le_one_right (by positivity) (by norm_num))
  exact h₂.trans (pow_le_pow_right₀ h (by decide))

theorem wave_bound (k : Point 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, |wave k x| ≤ M * min (radius x ^ 4) (1 + radius x ^ 2) := by
  let b := 3 * ‖k‖
  let M := max 1 (max (b ^ 4) (b ^ 2))
  have hM : 0 < M := lt_max_of_lt_left one_pos
  refine ⟨M, hM, fun x => ?_⟩
  have h : |k ⬝ᵥ x| ≤ b * radius x := (UniqueCFT.Observation.Deformation.dot_le k x).trans
    (mul_le_mul_of_nonneg_left (UniqueCFT.norm_le_euclidean_radius x) (by positivity))
  have hp (n : ℕ) : |k ⬝ᵥ x| ^ n ≤ b ^ n * radius x ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  obtain ⟨h₄, h₂⟩ := cosine_bounds (k ⬝ᵥ x)
  rw [mul_min_of_nonneg _ _ hM.le]
  refine le_min ((h₄.trans (hp 4)).trans ?_) ((h₂.trans (hp 2)).trans ?_)
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
    (le_add_of_nonneg_left zero_le_one) (sq_nonneg _) hM.le

/-- The lattice response converges to a finite continuum integral for
each momentum. No compact cutoff is inserted in the plane wave. -/
theorem wave_limit {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ} {A D : Tensor} (ht : HasStressTwoPoint ν z ℓ C K)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0) (k : Point 2) :
    (∀ a : ℝ, 0 < a → Summable (fun y : Site =>
      |latticeCovariance ν ℓ A D y * wave k (latticePoint a y)|)) ∧
    Integrable (fun x => C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) *
      wave k x) volume ∧
    Tendsto (fun a : ℝ => (a ^ 3)⁻¹ *
      ∑' y, latticeCovariance ν ℓ A D y * wave k (latticePoint a y))
      (𝓝[>] 0) (𝓝 (∫ x, C / radius x ^ 6 * contract A (transform (inversionMatrix x) D) *
        wave k x)) :=
  subtracted_of_bound ht hA htA hD htD (continuous_wave k) (wave_bound k)

end StressTensor.IsingIII.Covariance
end
