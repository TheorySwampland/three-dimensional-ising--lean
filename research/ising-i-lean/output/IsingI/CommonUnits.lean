module

public import IsingI.NonGaussian
public import IsingI.Variance
import NonGaussianQFT.ProbeTransfer

/-! One field and one mesh, before any test is chosen to specify the
unit. The multiplier is the reciprocal standard deviation in this law. -/

@[expose] public section
noncomputable section
namespace IsingI

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (integral_pow_fieldLaw_smul)

variable {ν : CriticalState} {a : ℕ → ℝ} {z : ℝ → NormalizationFactor}
  {p : NormalizationTest} {μ : FieldLaw} {R : WightmanFamily 2}

/-- The positive multiplier giving the test unit variance is determined
by the original centered law. -/
def inverseStandardDeviation (μ : FieldLaw) (p : NormalizationTest) : ℝ :=
  (Real.sqrt (∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure))⁻¹

theorem variance_multiplier {c : ℝ} (hc : 0 < c)
    (h : IsVarianceNormalized p (μ.map (fun ω => c • ω))) :
    c = inverseStandardDeviation μ p := by
  have he : c ^ 2 * (∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure) = 1 :=
    (integral_pow_fieldLaw_smul μ c p.test 2).symm.trans h.2.2
  have hroot := congrArg Real.sqrt he
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, Real.sqrt_one] at hroot
  exact eq_inv_of_mul_eq_one_left hroot

/-- The same factor c^4 multiplies both terms in the truncated expression. -/
theorem truncated_fourth_scale {T : WightmanFamily 2} {c : ℝ}
    (h : ∀ n f, T.W n f = (c : ℂ) ^ n * R.W n f)
    (F : Test 2 4) (P : Fin 4 → Fin 4 → Test 2 2) :
    T.W 4 F - wickSum (fun i j => T.W 2 (P i j)) =
      (c : ℂ) ^ 4 * (R.W 4 F - wickSum (fun i j => R.W 2 (P i j))) := by
  simp only [wickSum, h]
  ring

/-- A₁′. The same mesh works for all variance tests. Each reconstructed
family is a rescaling of the original family in every degree. -/
theorem exists_nonzero_qft_limit_all_tests (ν : CriticalState) :
    ∃ (a : ℕ → ℝ) (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2),
      FieldLimit ν a z μ R ∧ ∀ p : NormalizationTest,
        let c := inverseStandardDeviation μ p
        0 < c ∧ ∃ T : WightmanFamily 2, IsQFTLimit ν p a (μ.map (fun ω => c • ω)) T ∧
          ∀ n f, T.W n f = (c : ℂ) ^ n * R.W n f := by
  obtain ⟨a, z, μ, R, h⟩ := exists_nonzero_qft_limit_for ν
  refine ⟨a, z, μ, R, h, fun p => ?_⟩
  obtain ⟨c, T, hc, hT, hW⟩ := h.variance_units p
  have he := variance_multiplier hc hT.2.2.2.1
  rw [← he]
  exact ⟨hc, T, hT, hW⟩

/-- B₁′. Both fourth-order witnesses survive every such change of units.
This selected-sequence argument is independent of the all-scale theorem. -/
theorem exists_non_gaussian_qft_limit_all_tests (ν : CriticalState) :
    ∃ (a : ℕ → ℝ) (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2),
      NonGaussianLimit ν a z μ R ∧ ∀ p : NormalizationTest,
        let c := inverseStandardDeviation μ p
        0 < c ∧ ∃ T : WightmanFamily 2, IsNonGaussianQFTLimit ν p a
          (μ.map (fun ω => c • ω)) T ∧ ∀ n f, T.W n f = (c : ℂ) ^ n * R.W n f := by
  obtain ⟨a, z, μ, R, h⟩ := exists_non_gaussian_qft_limit_for ν
  refine ⟨a, z, μ, R, h, fun p => ?_⟩
  obtain ⟨c, T, hc, hT, hW⟩ := h.variance_units p
  have he := variance_multiplier hc hT.1.2.2.2.1
  rw [← he]
  exact ⟨hc, T, hT, hW⟩

end IsingI
end
