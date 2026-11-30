module

public import Mathlib.Probability.Moments.SubGaussian
public import NonzeroQFT.MomentMarginal

/-! Uniform moment bounds from sub-Gaussian estimates on probe evaluations. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem even_moment_bound_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) (k : ℕ) :
    Integrable (fun ω => (X ω) ^ (2 * k)) μ ∧
      (∫ ω, (X ω) ^ (2 * k) ∂μ) ≤ 2 * ((2 * k).factorial : ℝ) * Real.exp (c / 2) := by
  let F : ℝ := (2 * k).factorial
  have hF : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hplus : Integrable (fun ω => Real.exp (X ω)) μ := by
    simpa only [one_mul] using h.integrable_exp_mul 1
  have hminus : Integrable (fun ω => Real.exp (-X ω)) μ := by
    simpa only [neg_mul, one_mul] using h.integrable_exp_mul (-1)
  have hbound (ω : Ω) : (X ω) ^ (2 * k) ≤ F * (Real.exp (X ω) + Real.exp (-X ω)) :=
    calc
      (X ω) ^ (2 * k) = |X ω| ^ (2 * k) := (pow_abs_two_mul _).symm
      _ ≤ F * Real.exp |X ω| := by
        rw [mul_comm F]
        exact (div_le_iff₀ hF).mp (Real.pow_div_factorial_le_exp _ (abs_nonneg _) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_abs_le _) hF.le
  have hdom := (hplus.add hminus).const_mul F
  have hint := hdom.mono_nonneg (h.aestronglyMeasurable.pow (2 * k))
    (Eventually.of_forall fun ω => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    (Eventually.of_forall hbound)
  have hplus_le : (∫ ω, Real.exp (X ω) ∂μ) ≤ Real.exp (c / 2) := by
    simpa [mgf] using h.mgf_le 1
  have hminus_le : (∫ ω, Real.exp (-X ω) ∂μ) ≤ Real.exp (c / 2) := by
    simpa [mgf] using h.mgf_le (-1)
  refine ⟨hint, ?_⟩
  calc
    (∫ ω, (X ω) ^ (2 * k) ∂μ) ≤ ∫ ω, F * (Real.exp (X ω) + Real.exp (-X ω)) ∂μ :=
      integral_mono hint hdom hbound
    _ = F * ((∫ ω, Real.exp (X ω) ∂μ) + ∫ ω, Real.exp (-X ω) ∂μ) := by
      rw [integral_const_mul, integral_add hplus hminus]
    _ ≤ F * (Real.exp (c / 2) + Real.exp (c / 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hplus_le hminus_le) hF.le
    _ = 2 * ((2 * k).factorial : ℝ) * Real.exp (c / 2) := by
      rw [← two_mul, ← mul_assoc, mul_comm F (2 : ℝ)]

/-- The marginal sub-Gaussian estimate of `variance-field.md`, Eq. (1.5), supplies
the uniform second-moment bounds for products of probe evaluations. -/
theorem HasUniformProbeMomentBounds.of_subgaussian_marginals
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe} {a : ℕ → ℝ}
    (h : ∀ f : RealTest, ∃ c : ℝ≥0, ∀ j,
      HasSubgaussianMGF (fun ω : TemperedField => ω f) c (probeFieldLaw ν p (a j)).toMeasure) :
    HasUniformProbeMomentBounds ν p a := by
  apply HasUniformProbeMomentBounds.of_even_marginals
  intro k f
  obtain ⟨c, hc⟩ := h f
  exact ⟨2 * ((2 * k).factorial : ℝ) * Real.exp (c / 2),
    fun j => even_moment_bound_of_hasSubgaussianMGF (hc j) k⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
