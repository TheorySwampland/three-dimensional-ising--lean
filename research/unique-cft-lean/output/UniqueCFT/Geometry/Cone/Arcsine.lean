module

public import UniqueCFT.Geometry.Cone.Cap
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Pushforward of the uniform angle to the arcsine density. The derivative
vanishes at two endpoints only. All changes of variable use open intervals
and carry along absolute integrability. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory Set
open scoped Real

private theorem mean_half {F : ℝ → ℝ} (hi : Integrable (fun θ => F (z θ)) turn) :
    mean (fun θ => F (z θ)) = (∫ θ in Ioo 0 π, F (z θ)) / π := by
  let g := fun θ => F (z θ)
  have hlo : π ≤ 2 * π := by linarith [Real.pi_pos]
  have hI : IntegrableOn g (Ioc 0 (2 * π)) := hi
  have h₁ : IntervalIntegrable g volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
      (hI.mono_set (Ioc_subset_Ioc_right hlo))
  have h₂ : IntervalIntegrable g volume π (2 * π) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlo).mpr
      (hI.mono_set (Ioc_subset_Ioc_left Real.pi_pos.le))
  have hs : (∫ θ in π..2 * π, g θ) = ∫ θ in (0 : ℝ)..π, g θ := by
    have hs := intervalIntegral.integral_comp_sub_left (a := π) (b := 2 * π) g (2 * π)
    have he : ∀ θ : ℝ, g (2 * π - θ) = g θ := by
      intro θ
      simp only [g, z, Real.cos_two_pi_sub]
    simpa only [he, sub_self, show 2 * π - π = π by ring] using hs
  change (∫ θ, g θ ∂turn) / (2 * π) = (∫ θ in Ioo 0 π, g θ) / π
  rw [turn, ← intervalIntegral.integral_of_le turn_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, hs,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  ring

/-- Arcsine pushforward formula with the exact normalization and an
integrability conclusion for the density-weighted function. -/
theorem mean_arcsine {F : ℝ → ℝ} (hi : Integrable (fun θ => F (z θ)) turn) :
    IntegrableOn (fun x => F x / (π * Real.sqrt (x * (1 - x)))) (Ioo 0 1) ∧
    (∫ x in Ioo 0 1, F x / (π * Real.sqrt (x * (1 - x)))) =
      mean (fun θ => F (z θ)) := by
  have ha : StrictAntiOn z (Icc 0 π) := by
    intro u hu v hv huv
    unfold z
    linarith [Real.strictAntiOn_cos hu hv huv]
  have hi' : InjOn z (Ioo 0 π) := ha.injOn.mono Ioo_subset_Icc_self
  have himage : z '' Ioo 0 π = Ioo 0 1 := by
    rw [continuous_z.continuousOn.image_Ioo_of_strictAntiOn Real.pi_pos.le ha]
    norm_num [z]
  have hd : ∀ θ ∈ Ioo 0 π, HasDerivWithinAt z (-Real.sin θ / 2) (Ioo 0 π) θ := by
    intro θ _
    exact (((Real.hasDerivAt_cos θ).const_add 1).div_const 2).hasDerivWithinAt
  let G := fun x => F x / (π * Real.sqrt (x * (1 - x)))
  have he : EqOn (fun θ => |-Real.sin θ / 2| • G (z θ))
      (fun θ => F (z θ) / π) (Ioo 0 π) := by
    intro θ hθ
    have hp := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have heq : z θ * (1 - z θ) = (Real.sin θ / 2)^2 := by
      unfold z
      nlinarith [Real.sin_sq_add_cos_sq θ]
    dsimp only [G, smul_eq_mul]
    rw [heq, Real.sqrt_sq (by positivity), neg_div, abs_neg, abs_of_pos (by positivity)]
    field_simp
  have hInt := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi' G
  have hVal := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi' G
  rw [himage, integrableOn_congr_fun he measurableSet_Ioo] at hInt
  rw [himage, setIntegral_congr_fun measurableSet_Ioo he, integral_div, ← mean_half hi] at hVal
  refine ⟨hInt.mpr ?_, hVal⟩
  exact (IntegrableOn.mono_set (show IntegrableOn (fun θ => F (z θ))
    (Ioc 0 (2 * π)) volume from hi) (Ioo_subset_Ioc_self.trans
      (Ioc_subset_Ioc_right (show π ≤ 2 * π by linarith [Real.pi_pos])))).div_const _

/-- The cap identity on a vertical reading l at length t. -/
def AverageAt (l : ℝ → ℝ) (t b : ℝ) : Prop :=
  IntegrableOn (fun x => l (t / x) / (π * Real.sqrt (x * (1 - x)))) (Ioo 0 1) ∧
    (∫ x in Ioo 0 1, l (t / x) / (π * Real.sqrt (x * (1 - x)))) = b

/-- The common positive height measure and exhaustion data imply the
complete cap identity, with absolute convergence at the infinite end. -/
theorem CapReading.averageAt {ν : Measure (ℝ × ℝ)} {t : ℝ}
    {H : ℝ → ℝ → ℝ} {C L : ℝ → ℝ} (h : CapReading ν t H C L) :
    AverageAt L t (mean C) := by
  obtain ⟨hi, he⟩ := mean_arcsine (F := fun x => L (t / x)) h.equalMean.right
  exact ⟨hi, he.trans h.equalMean.eq.symm⟩

end UniqueCFT.Geometry.Cone
end
