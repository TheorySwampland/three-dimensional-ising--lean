module

public import StressTensor.Affine.Posterior.TiltBase
import UniqueCFT.Observation.Entropy.Parameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover a square moment from a family of first moments. The positive
shift t = ‖X‖₂ in the tilting density avoids zeros and gives the identity
E[(t + X) X] = t E[t + X]. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open MeasureTheory Filter UniqueCFT.Observation Translation

variable {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y} [IsProbabilityMeasure ρ]
    {X : Y → ℝ} {M : ℝ}

theorem dual_square_sharp (hX : Measurable X) (h0 : ∀ y, 0 ≤ X y)
    (hb : ∃ B, ∀ y, X y ≤ B) (hM : 0 ≤ M)
    (h : ∀ μ : Measure Y, IsProbabilityMeasure μ → Tilt μ ρ → (∫ y, X y ∂μ) ≤ M) :
    IntegralBound ρ (fun y => X y ^ 2) (M ^ 2) := by
  obtain ⟨B, hB⟩ := hb
  have h2 : MemLp X 2 ρ := MemLp.of_bound hX.aestronglyMeasurable B
    (.of_forall fun y => (Real.norm_of_nonneg (h0 y)).trans_le (hB y))
  have hi := h2.integrable (by norm_num)
  let t := ‖h2.toLp X‖
  have ht : 0 ≤ t := norm_nonneg _
  have ht2 : (∫ y, X y ^ 2 ∂ρ) = t ^ 2 := L2Bound.integral_eq_norm_sq h2
  refine ⟨h2.integrable_sq, ht2.trans_le (pow_le_pow_left₀ ht ?_ 2)⟩
  rcases ht.eq_or_lt with hzero | ht'
  · exact hzero.ge.trans hM
  let A := t + ∫ y, X y ∂ρ
  have hA : t ≤ A := le_add_of_nonneg_right (integral_nonneg h0)
  have hA' := ht'.trans_le hA
  let g := fun y => A⁻¹ * (t + X y)
  have hg : IsDensity ρ g := by
    refine ⟨.of_forall fun y => mul_pos (inv_pos.mpr hA') (add_pos_of_pos_of_nonneg ht' (h0 y)),
      ((integrable_const t).add hi).const_mul _, ?_⟩
    unfold g
    rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const,
      probReal_univ, one_smul, inv_mul_cancel₀ hA'.ne']
  have hc : L2Bound ρ (fun _ => t) t :=
    L2Bound.of_integral_le (memLp_const _) ht (by simp)
  have hl : L2Bound ρ X t := ⟨h2, le_rfl⟩
  have hg2 : L2Bound ρ g 2 := by
    apply ((hc.add hl).const_mul A⁻¹).mono
    rw [abs_of_pos (inv_pos.mpr hA'), inv_mul_le_iff₀ hA']
    linarith only [hA]
  have hm := h _ hg.isProbabilityMeasure ⟨g, hg, hg2, rfl⟩
  rw [hg.integral_densityMeasure, expectation] at hm
  have he (y : Y) : g y * X y = A⁻¹ * (t * X y + X y ^ 2) := by
    unfold g
    ring
  simp only [he] at hm
  rw [integral_const_mul, integral_add (hi.const_mul _) h2.integrable_sq, integral_const_mul,
    ht2, show t * (∫ y, X y ∂ρ) + t ^ 2 = A * t by unfold A; ring,
    inv_mul_cancel_left₀ hA'.ne'] at hm
  exact hm

theorem dual_square (hX : Measurable X) (h0 : ∀ y, 0 ≤ X y)
    (hb : ∃ B, ∀ y, X y ≤ B) (hM : 0 ≤ M)
    (h : ∀ μ : Measure Y, IsProbabilityMeasure μ → Tilt μ ρ → (∫ y, X y ∂μ) ≤ M) :
    IntegralBound ρ (fun y => X y ^ 2) ((2 * M) ^ 2) :=
  (dual_square_sharp hX h0 hb hM h).relax
    (pow_le_pow_left₀ hM (by linarith only [hM]) _)

end StressTensor.Affine.Posterior
end
