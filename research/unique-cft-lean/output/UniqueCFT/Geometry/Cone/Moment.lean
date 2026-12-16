module

public import UniqueCFT.Geometry.Cone.Arcsine

/-! Simple comparisons and subtraction for the arcsine averages. In
particular a reading affine in the inverse length can be removed before
the two infinite rays are paired. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory Set
open scoped Real

variable {l m : ℝ → ℝ} {t a b : ℝ}

/-- Subtraction is legitimate before passing to an unbounded ray. -/
theorem AverageAt.sub (hl : AverageAt l t a) (hm : AverageAt m t b) :
    AverageAt (fun r => l r - m r) t (a - b) := by
  unfold AverageAt
  simp only [sub_div]
  exact ⟨hl.1.sub hm.1, by rw [integral_sub hl.1 hm.1, hl.2, hm.2]⟩

/-- Only the lengths at least t are sampled by this average. -/
theorem AverageAt.congr (hl : AverageAt l t a) (ht : 0 < t)
    (he : ∀ r, t ≤ r → l r = m r) (hab : a = b) :
    AverageAt m t b := by
  have heq : EqOn (fun x => l (t / x) / (π * Real.sqrt (x * (1 - x))))
      (fun x => m (t / x) / (π * Real.sqrt (x * (1 - x)))) (Ioo 0 1) := by
    intro x hx
    dsimp only
    rw [he _ ((le_div_iff₀ hx.1).mpr (mul_le_of_le_one_right ht.le hx.2.le))]
  exact ⟨(integrableOn_congr_fun heq measurableSet_Ioo).mp hl.1,
    (setIntegral_congr_fun measurableSet_Ioo heq).symm.trans (hl.2.trans hab)⟩

private theorem integral_z : (∫ θ, z θ ∂turn) = π := by
  have hi : Integrable z turn := continuous_z.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf : Function.Periodic z (2 * π) := fun θ => by simp [z]
  have eq : (fun θ => z (θ - π)) = (fun θ => 1 - z θ) := by
    funext θ
    rw [z, z, Real.cos_sub_pi]
    ring
  have h := integral_shift hf π
  rw [eq, integral_sub (integrable_const _) hi, turn_integral_const] at h
  linarith

/-- The arcsine measure has total mass one and first moment one half. -/
theorem average_affine (ht : 0 < t) (A B : ℝ) :
    AverageAt (fun r => A + B / r) t (A + B / (2 * t)) := by
  let F := fun x => A + B / (t / x)
  have heq : ∀ x, F x = A + (B / t) * x := by
    intro x
    rw [show F x = A + B / (t / x) by rfl, div_div_eq_mul_div]
    ring
  have hi : Integrable z turn := continuous_z.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf : Integrable (fun θ => F (z θ)) turn := by
    simp only [heq]
    exact (integrable_const A).add (hi.const_mul _)
  obtain ⟨hint, hv⟩ := mean_arcsine (F := F) hf
  refine ⟨hint, hv.trans ?_⟩
  unfold mean
  simp only [heq]
  rw [integral_add (integrable_const A) (hi.const_mul _), turn_integral_const, integral_const_mul,
    integral_z]
  field_simp

/-- A nondecreasing reading is bounded above by its outward average. -/
theorem AverageAt.le (hl : AverageAt l t a) (ht : 0 < t)
    (hm : MonotoneOn l (Ici t)) : l t ≤ a := by
  have hc : AverageAt (fun _ => l t) t (l t) := by
    simpa only [zero_div, add_zero] using average_affine ht (l t) 0
  rw [← hl.2]
  refine hc.2.ge.trans (setIntegral_mono_on hc.1 hl.1 measurableSet_Ioo ?_)
  intro x hx
  have htx : t ≤ t / x :=
    (le_div_iff₀ hx.1).mpr (mul_le_of_le_one_right ht.le hx.2.le)
  exact div_le_div_of_nonneg_right (hm le_rfl htx htx) (by positivity)

end UniqueCFT.Geometry.Cone
end
