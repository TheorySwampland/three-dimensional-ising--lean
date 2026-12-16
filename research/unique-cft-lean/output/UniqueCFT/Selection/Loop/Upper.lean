module

public import UniqueCFT.Selection.Loop.Prefix

/-! Smoothing a one-sided fixed-angle loop estimate. The anchor cost
is paid on a compact time window. Its whole contribution is controlled
by the original time kernel at the same center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Filter Real Set

variable {H W Y : ℝ → ℝ} {a c A B D L E α t : ℝ}

/-- A bounded negative-time contribution can be added before taking the
two-sided convolution. The coefficient of the work term is unchanged. -/
theorem extend_upper (hp : ∀ u, 0 ≤ Y u) (hw : ∀ u, 0 ≤ W u)
    (hac : a ≤ c) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hleft : ∀ u, u < 0 → H u ≤ E)
    (hright : ∀ u, 0 ≤ u → H u ≤ A + B * (∫ s in a..c, Y (u + s)) + D * W u) :
    ∀ u, H u ≤ max E A + B * (∫ s in a..c, Y (u + s)) + D * W u := by
  intro u
  rcases lt_or_ge u 0 with hu | hu
  · have hy := intervalIntegral.integral_nonneg (f := fun s => Y (u + s))
      (μ := volume) hac (fun _ _ => hp _)
    exact ((hleft u hu).trans (le_max_left _ _)).trans
      ((le_add_of_nonneg_right (mul_nonneg hb hy)).trans
        (le_add_of_nonneg_right (mul_nonneg hd (hw _))))
  exact (hright u hu).trans (add_le_add (add_le_add (le_max_right _ _) le_rfl) le_rfl)

/-- The fixed-angle bound after convolution. No sign of H is required. -/
theorem smooth_upper (hα : 0 < α) (hb : 0 ≤ B) (hac : a ≤ c)
    (ha : -L ≤ a) (hc : c ≤ L)
    (hm : Measurable Y) (hp : ∀ u, 0 ≤ Y u)
    (hy : Weighted α Y t) (hh : Weighted α H t) (hw : Weighted α W t)
    (h : ∀ u, H u ≤ A + B * (∫ s in a..c, Y (u + s)) + D * W u) :
    smooth α H t ≤ A + B * ((c - a) * (exp (α * L) * smooth α Y t)) + D * smooth α W t := by
  obtain ⟨hi, hbnd⟩ := hy.window hα hm hp hac ha hc
  have h₁ := (kernel_integrable hα).mul_const A
  have h₂ := Integrable.const_mul hi B
  have h₃ := Integrable.const_mul hw D
  have h₄ := h₁.add h₂
  have h₅ := h₄.add h₃
  simp only [Pi.add_def] at h₄ h₅
  have ht := integral_mono hh h₅ (by
    intro v
    apply (mul_le_mul_of_nonneg_left (h (t + v)) (timeKernel_nonneg hα v)).trans_eq
    ring)
  rw [integral_add h₄ h₃, integral_add h₁ h₂, integral_mul_const, kernel_mass hα, one_mul,
    integral_const_mul, integral_const_mul] at ht
  exact ht.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbnd hb)) le_rfl)

end UniqueCFT.Selection.Loop
end
