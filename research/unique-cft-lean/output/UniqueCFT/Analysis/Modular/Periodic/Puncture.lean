module

public import UniqueCFT.Analysis.Modular.Periodic.PunctureReflection
public import UniqueCFT.Analysis.Modular.Periodic.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rigidity with one missing boundary point. After reflection and
removal of the singularity, both outer boundaries of the double strip
coincide, so the periodic strip theorem applies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex Set
open scoped ComplexConjugate Real

variable {F : ℂ → ℂ} {a : ℝ}

private theorem constant_on_centered_strip {H : ℂ → ℂ} {D : ℝ} (ha : 0 < a)
    (hd : DifferentiableOn ℂ H {z | -a < z.im ∧ z.im < a})
    (hc : ContinuousOn H {z | -a ≤ z.im ∧ z.im ≤ a})
    (hb : ∀ z : ℂ, -a ≤ z.im → z.im ≤ a → ‖H z‖ ≤ D)
    (he : ∀ t : ℝ, H (t + a * I) = H (t - a * I))
    (z : ℂ) (hl : -a ≤ z.im) (hr : z.im ≤ a) : H z = H (a * I) := by
  let K := fun w : ℂ => H (w - a * I)
  have hd' : DifferentiableOn ℂ K {w | 0 < w.im ∧ w.im < a + a} := by
    refine hd.comp (differentiable_id.sub_const _).differentiableOn ?_
    intro w hw
    change -a < (w - a * I).im ∧ (w - a * I).im < a
    simp only [sub_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, zero_mul, add_zero]
    constructor <;> linarith [hw.1, hw.2]
  have hm (w : ℂ) (hw : 0 ≤ w.im) (hw' : w.im ≤ a + a) :
      -a ≤ (w - a * I).im ∧ (w - a * I).im ≤ a := by
    simp only [sub_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, zero_mul, add_zero]
    constructor <;> linarith
  have hc' : ContinuousOn K {w | 0 ≤ w.im ∧ w.im ≤ a + a} :=
    hc.comp (continuous_id.sub continuous_const).continuousOn fun w hw => hm w hw.1 hw.2
  have hb' (w : ℂ) (hw : 0 ≤ w.im) (hw' : w.im ≤ a + a) : ‖K w‖ ≤ D :=
    hb _ (hm w hw hw').1 (hm w hw hw').2
  have he' (t : ℝ) : K (t + ((a + a : ℝ) : ℂ) * I) = K t := by
    unfold K
    rw [ofReal_add, show (t : ℂ) + (a + a : ℂ) * I - a * I = t + a * I by ring]
    exact he t
  have h (w : ℂ) (hw : -a ≤ w.im) (hw' : w.im ≤ a) : H w = K 0 := by
    have hwq : (w + a * I).im = w.im + a := by simp
    simpa only [K, add_sub_cancel_right] using
      (strip_constant (add_pos ha ha) hd' hd' hc' hc' hb' hb' he' he'
        (w + a * I) (by linarith) (by linarith)).1
  exact (h z hl hr).trans (h (a * I) (by simp; linarith) (by simp)).symm

/-- All values of the closed strip except possibly the omitted point
coincide. No limit prescribed at that point is needed. -/
theorem strip_real_constant_of_width (ha : 0 < a)
    (hF : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < a})
    (hcF : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ a ∧ z ≠ 0})
    {C : ℝ} (hbF : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ a → z ≠ 0 → ‖F z‖ ≤ C)
    (hL : ∀ t : ℝ, t ≠ 0 → (F t).im = 0)
    (hR : ∀ t : ℝ, (F (t + a * I)).im = 0)
    (z : ℂ) (hl : 0 ≤ z.im) (hr : z.im ≤ a) (hn : z ≠ 0) :
    F z = F (a * I) := by
  obtain ⟨H, hd, hc, hb, he⟩ := Strip.fill_reflection ha hF hcF hbF hL
  have hu (w : ℂ) (hw : 0 ≤ w.im) (hw' : w ≠ 0) : H w = F w := by
    rw [he w hw', Strip.reflect, ite_eq_left hw]
  have hmatch (t : ℝ) : H (t + a * I) = H (t - a * I) := by
    have hp : 0 < ((t : ℂ) + a * I).im := by simpa using ha
    have hq : ((t : ℂ) - a * I).im < 0 := by simpa using ha
    rw [hu _ hp.le (by intro h; rw [h] at hp; exact lt_irrefl _ hp),
      he _ (by intro h; rw [h] at hq; exact lt_irrefl _ hq), Strip.reflect,
      ite_eq_right (not_le.mpr hq), map_sub, map_mul, conj_ofReal, conj_ofReal, conj_I,
      mul_neg, sub_neg_eq_add, conj_eq_iff_im.mpr (hR t)]
  have hp : 0 < ((a : ℂ) * I).im := by simpa using ha
  rw [← hu _ hl hn, ← hu _ hp.le (by intro h; rw [h] at hp; exact lt_irrefl _ hp)]
  exact constant_on_centered_strip ha hd hc hb hmatch z ((neg_nonpos.mpr ha.le).trans hl) hr

/-- Real boundary values with a missing value at the origin, at width π. -/
theorem strip_real_constant
    (hF : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < π})
    (hcF : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z ≠ 0})
    {C : ℝ} (hbF : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z ≠ 0 → ‖F z‖ ≤ C)
    (hL : ∀ t : ℝ, t ≠ 0 → (F t).im = 0)
    (hR : ∀ t : ℝ, (F (t + π * I)).im = 0)
    (t : ℝ) (ht : t ≠ 0) : F t = F (π * I) ∧ F (t + π * I) = F (π * I) := by
  have h := strip_real_constant_of_width Real.pi_pos hF hcF hbF hL hR
  have hp : ((t : ℂ) + π * I).im = π := by simp
  exact ⟨h t le_rfl Real.pi_pos.le (ofReal_ne_zero.mpr ht),
    h _ (hp.symm ▸ Real.pi_pos.le) hp.le
      (fun he => Real.pi_ne_zero (hp.symm.trans (congrArg Complex.im he)))⟩

end UniqueCFT.Modular
end
