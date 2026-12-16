module

public import UniqueCFT.Entropy.Kosaki.Scalar
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating complementary rows in the purification formula

For a positive row weight p the substitution t ↦ p²/t pairs the two
resolvent integrands. Their sum becomes a single scalar logarithmic
integral. The zero-weight rows are handled without dividing by p.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Set MeasureTheory

variable {p : ℝ} {f g : ℝ → ℝ}

private theorem envelope_integral (hp : 0 ≤ p) :
    IntegrableOn (fun t => p * (1 / (p^2+t) - 1 / (1+t))) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), p * (1 / (p^2+t) - 1 / (1+t))) = -2 * (p * Real.log p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have hn := pow_pos hp 2
  refine ⟨(Kosaki.integrableOn_sub hn).const_mul _, ?_⟩
  rw [integral_const_mul, Kosaki.integral_sub hn, Real.log_pow]
  push_cast
  ring

theorem row_integrable (hp : 0 ≤ p) (hc : ContinuousOn f (Ioi 0))
    (hb : ∀ t : ℝ, 0 < t → 0 ≤ f t ∧ f t + p / (1+t) ≤ p / (t+p^2)) :
    IntegrableOn f (Ioi 0) := by
  refine (envelope_integral hp).1.mono_nonneg
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hb t ht).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_one, add_comm (p^2)]
    exact le_sub_iff_add_le.mpr (hb t ht).2

/-- Inversion preserves the integral after inserting the positive Jacobian. -/
theorem row_inversion (hp : 0 < p) (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun t => p^2 / t^2 * g (p^2/t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), g t) = ∫ t in Ioi (0 : ℝ), p^2 / t^2 * g (p^2/t) := by
  let T (t : ℝ) := p^2/t
  have hi : Function.Involutive T := fun _ => div_div_cancel₀ (pow_ne_zero 2 hp.ne')
  have he : T '' Ioi 0 = Ioi 0 := by
    refine Subset.antisymm (image_subset_iff.mpr fun t ht => div_pos (pow_pos hp 2) ht)
      fun t ht => ⟨T t, div_pos (pow_pos hp 2) ht, hi t⟩
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivWithinAt T (-(p^2/t^2)) (Ioi 0) t := by
    have ht' : t ≠ 0 := (mem_Ioi.mp ht).ne'
    have h := ((hasDerivAt_const t (p^2)).div (hasDerivAt_id' t) ht').hasDerivWithinAt (s := Ioi 0)
    simp only [zero_mul, zero_sub, mul_one, neg_div] at h
    exact h
  have h₁ := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    hi.injective.injOn g
  have h₂ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi.injective.injOn g
  simp only [he, abs_neg, abs_div, fun a : ℝ => abs_of_nonneg (sq_nonneg a), smul_eq_mul] at h₁ h₂
  exact ⟨h₁.mp hg, h₂⟩

theorem row_integral (hp : 0 ≤ p) (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hz : p = 0 → ∀ t : ℝ, 0 < t → f t = 0 ∧ g t = 0)
    (he : ∀ t : ℝ, 0 < t → 0 < p →
      t * (f t + p / (1 + t)) + (p^2 / t) * (g (p^2 / t) + p / (1 + p^2 / t)) = p) :
    (∫ t in Ioi (0 : ℝ), f t) + (∫ t in Ioi (0 : ℝ), g t) = -2 * (p * Real.log p) := by
  rcases hp.eq_or_lt with h | h
  · rw [← integral_add hf hg]
    have hu : EqOn (fun t => f t + g t) (fun _ => 0) (Ioi (0 : ℝ)) :=
      fun t ht => by simp only [(hz h.symm t ht).1, (hz h.symm t ht).2, add_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hu, h.symm]
    simp
  obtain ⟨hi, ht⟩ := row_inversion h hg
  rw [ht, ← integral_add hf hi, ← (envelope_integral hp).2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hy := he t ht' h
  apply (mul_right_inj' ht'.ne').mp
  calc
    _ = (t * (f t + p / (1+t)) + p^2/t * (g (p^2/t) + p / (1+p^2/t))) -
        (t * (p/(1+t)) + p^2/t * (p/(1+p^2/t))) := by field_simp; ring
    _ = _ := by rw [hy]; field_simp; ring

end UniqueCFT.Entropy.PulseWord.Algebra
end
