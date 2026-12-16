module

public import UniqueCFT.Entropy.Cocycle.Resolution
public import UniqueCFT.Entropy.Cocycle.WeightBasic

/-! A universal weighted cocycle estimate from the resolvent compression
inequality. Neither the weight nor the constant depends on the spectrum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Cocycle

open MeasureTheory FourierTransform Filter PulseWord.Algebra.Spectrum
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] (a : ι → ℝ) (b : κ → ℝ) (v : ι → H) (w : κ → H)

/-- Logarithmic integration of a finite resolvent comparison. -/
theorem integral_gap (h₀ : ∑ i, v i = ∑ j, w j)
    (hm : ∑ i, ‖v i‖ ^ 2 = ∑ j, ‖w j‖ ^ 2)
    (h : ∀ y : ℝ, 0 < y →
      ‖(∑ i, (y / (y + Real.exp (a i))) • v i) -
        ∑ j, (y / (y + Real.exp (b j))) • w j‖ ^ 2 ≤
        (∑ i, y / (y + Real.exp (a i)) * ‖v i‖ ^ 2) -
          ∑ j, y / (y + Real.exp (b j)) * ‖w j‖ ^ 2) :
    (∫ u, ‖vector a v u - vector b w u‖ ^ 2) ≤
      (∑ j, b j * ‖w j‖ ^ 2) - ∑ i, a i * ‖v i‖ ^ 2 := by
  have hg (u : ℝ) : ‖vector a v u - vector b w u‖ ^ 2 ≤ scalar a v u - scalar b w u := by
    rw [vector_eq, vector_eq, h₀, sub_sub_sub_cancel_right, scalar_eq, scalar_eq, hm,
      sub_sub_sub_cancel_right]
    exact h _ (Real.exp_pos _)
  have hs := (scalar_integrable a v).sub (scalar_integrable b w)
  have hi : Integrable (fun u => ‖vector a v u - vector b w u‖ ^ 2) := by
    refine hs.mono'
      (((continuous_vector a v).sub (continuous_vector b w)).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hg u
  refine (integral_mono hi hs hg).trans_eq ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (scalar_integrable a v) (scalar_integrable b w),
    integral_scalar, integral_scalar, neg_sub_neg]

variable [CompleteSpace H]

/-- The weighted phase distance is bounded by the logarithmic spectral
defect, with coefficient one. -/
theorem weighted_integral (h₀ : ∑ i, v i = ∑ j, w j)
    (hm : ∑ i, ‖v i‖ ^ 2 = ∑ j, ‖w j‖ ^ 2)
    (h : ∀ y : ℝ, 0 < y →
      ‖(∑ i, (y / (y + Real.exp (a i))) • v i) -
        ∑ j, (y / (y + Real.exp (b j))) • w j‖ ^ 2 ≤
        (∑ i, y / (y + Real.exp (a i)) * ‖v i‖ ^ 2) -
          ∑ j, y / (y + Real.exp (b j)) * ‖w j‖ ^ 2) :
    (∫⁻ s, weight s * ENNReal.ofReal (dist
      (∑ i, wave s (Real.exp (a i)) • v i) (∑ j, wave s (Real.exp (b j)) • w j)) ^ 2) ≤
      ENNReal.ofReal ((∑ j, b j * ‖w j‖ ^ 2) - ∑ i, a i * ‖v i‖ ^ 2) := by
  have ha := vector_integrable a v
  have hb := vector_integrable b w
  have ht : Integrable (𝓕 (fun u => vector a v u - vector b w u)) := by
    rw [funext (transform_sub ha hb)]
    exact (transform_vector_integrable a v).sub (transform_vector_integrable b w)
  refine le_trans (le_of_eq (weighted_plancherel
    (f := fun u => vector a v u - vector b w u)
    ((continuous_vector a v).sub (continuous_vector b w)) (ha.sub hb) ht
    (fun _ => dist_nonneg) ?_)) (ENNReal.ofReal_le_ofReal (integral_gap a b v w h₀ hm h))
  intro t ht'
  rw [transform_sub ha hb, transform_vector_factor _ _ ht', transform_vector_factor _ _ ht',
    h₀, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, dist_eq_norm]

end UniqueCFT.Entropy.Cocycle
end
