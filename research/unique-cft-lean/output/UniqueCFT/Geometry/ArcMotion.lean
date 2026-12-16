module

public import UniqueCFT.Geometry.ArcPatch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Localization of the symmetric difference of a disk patch and its
rotation. Rotational invariance of the unmodified disk keeps the
difference in a strip of thickness proportional to the angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.CapGraph

open Set Real Metric

/-- Inverse rotation, used to test membership in the moving region. -/
def turn (h : ℝ) (z : ℂ) : ℂ := Circle.exp (-h) * z

def moved (g : CapGraph) (h : ℝ) := turn h ⁻¹' g.body

theorem turn_zero (z : ℂ) : turn 0 z = z := by simp [turn]

theorem turn_norm (h : ℝ) (z : ℂ) : ‖turn h z‖ = ‖z‖ := by
  rw [turn, norm_mul, Circle.norm_coe, one_mul]

theorem turn_dist (h : ℝ) (z : ℂ) : dist (turn h z) z ≤ |h| * ‖z‖ := by
  rw [turn, dist_eq_norm, ← sub_one_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Circle.coe_exp, mul_comm]
  simpa only [Real.norm_eq_abs, abs_neg] using
    norm_exp_I_mul_ofReal_sub_one_le (x := -h)

theorem continuous_turn : Continuous (Function.uncurry turn) := by
  have hh : Continuous (fun p : ℝ × ℂ => ((Circle.exp (-p.1) : Circle) : ℂ)) :=
    continuous_subtypeVal.comp (Circle.exp.continuous.comp continuous_fst.neg)
  exact hh.mul continuous_snd

theorem turn_re (h : ℝ) (z : ℂ) :
    (turn h z).re = cos h * z.re + sin h * z.im := by
  rw [turn, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem turn_im (h : ℝ) (z : ℂ) :
    (turn h z).im = cos h * z.im - sin h * z.re := by
  rw [turn, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

variable {g : CapGraph} {h : ℝ} {z w : ℂ}

theorem patch (hx : ¬(w ∈ g.body ↔ ‖w‖ < g.T)) :
    0 < w.re ∧ w.re < g.b ∧ g.T / 2 ≤ w.im :=
  ⟨lt_of_not_ge fun hu => hx (g.outside (Or.inl hu)),
    lt_of_not_ge fun hu => hx (g.outside (Or.inr hu)),
    le_of_not_gt fun hu => hx (g.low hu)⟩

private theorem strip_of_close (hx : ¬(w ∈ g.body ↔ ‖w‖ < g.T))
    (hd : dist z w < g.T / 8) : z ∈ g.strip := by
  obtain ⟨h₁, h₂, h₃⟩ := patch hx
  rw [dist_eq_norm] at hd
  have hr := (Complex.abs_re_le_norm (z - w)).trans_lt hd
  have hi := (Complex.abs_im_le_norm (z - w)).trans_lt hd
  rw [Complex.sub_re, abs_lt] at hr
  rw [Complex.sub_im, abs_lt] at hi
  exact ⟨abs_lt.mpr ⟨by linarith [g.short], by linarith [g.short]⟩, by linarith⟩

/-- Every changed point is in the common chart, at both angles. -/
theorem strips (hh : |h| < 1 / 16) (hx : ¬(z ∈ g.body ↔ z ∈ g.moved h)) :
    z ∈ g.strip ∧ turn h z ∈ g.strip ∧ ‖z‖ ≤ 2 * g.T := by
  change ¬(z ∈ g.body ↔ turn h z ∈ g.body) at hx
  have hn : ‖z‖ ≤ 2 * g.T := by
    by_cases h₁ : z ∈ g.body
    · exact g.bounded h₁
    have h₂ : turn h z ∈ g.body := by tauto
    simpa only [turn_norm] using g.bounded h₂
  have hd : dist (turn h z) z < g.T / 8 := (turn_dist h z).trans_lt
    (by linarith only [mul_lt_mul_of_pos_right hh g.pos,
      mul_le_mul_of_nonneg_left hn (abs_nonneg h)])
  have hp : ¬(z ∈ g.body ↔ ‖z‖ < g.T) ∨ ¬(turn h z ∈ g.body ↔ ‖turn h z‖ < g.T) := by
    rw [turn_norm]
    tauto
  have hz : ∀ w : ℂ, dist w w < g.T / 8 := fun _ => by rw [dist_self]; linarith [g.pos]
  rcases hp with hp | hp
  · exact ⟨strip_of_close hp (hz _), strip_of_close hp hd, hn⟩
  exact ⟨strip_of_close hp (by rwa [dist_comm]), strip_of_close hp (hz _), hn⟩

/-- Signed vertical distance from the old graph is bounded by 4T |h|. -/
theorem localized (hh : 0 < h) (hs : h < 1 / 16) (hx : ¬(z ∈ g.body ↔ z ∈ g.moved h)) :
    |z.re| < g.T / 2 ∧ |z.im - g.height z.re| < h * (5 * g.T) := by
  obtain ⟨hu, hv, hn⟩ := strips (by rwa [abs_of_pos hh]) hx
  refine ⟨hu.1, ?_⟩
  have hd := (turn_dist h z).trans (mul_le_mul_of_nonneg_left hn (abs_nonneg h))
  rw [dist_eq_norm, abs_of_pos hh] at hd
  have hr := (Complex.abs_re_le_norm (turn h z - z)).trans hd
  have hi := (Complex.abs_im_le_norm (turn h z - z)).trans hd
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im, abs_le] at hi
  have hf := abs_le.mp ((g.change _ _).trans hr)
  change ¬(z ∈ g.body ↔ turn h z ∈ g.body) at hx
  rw [g.on_strip hu, g.on_strip hv] at hx
  by_cases ht : z.im < g.height z.re
  · have hx' : ¬(turn h z).im < g.height (turn h z).re := fun he => hx (iff_of_true ht he)
    rw [abs_of_neg (sub_neg.mpr ht)]
    linarith [mul_pos hh g.pos]
  · have hx' : (turn h z).im < g.height (turn h z).re := by tauto
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt ht))]
    linarith [mul_pos hh g.pos]

end UniqueCFT.Geometry.CapGraph
end
