module

public import UniqueCFT.Entropy.Loop.Corner.PivotHeight
public import UniqueCFT.Entropy.Loop.Fillet.Arrival
public import UniqueCFT.Entropy.Repair.Tie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The pivot edge is contained in two lines and, for positive
radius, a circle whose center does not lie on the edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot

open Set MeasureTheory Real

variable {s T β : ℝ} {z : ℂ}

private def center (s T β : ℝ) := Complex.mk 0 (tan (β/2)*T - s/cos (β/2))

private theorem edge_class (hs : 0 ≤ s) (hb : β ∈ Icc 0 (π/2))
    (hz : z.im = pivotHeight s T β z.re) :
    tan (β/2)*z.re + 1*z.im = tan (β/2)*T ∨
    -tan (β/2)*z.re + 1*z.im = tan (β/2)*T ∨
    0 < s ∧ dist z (center s T β) = s := by
  rcases le_or_gt (s*sin (β/2)) |z.re| with hx|hx
  · rw [pivotHeight_ray hs (pivot_cos_pos hb) hx,room] at hz
    rcases le_total 0 z.re with h|h
    · rw [abs_of_nonneg h] at hz
      exact Or.inl (by linarith only [hz])
    rw [abs_of_nonpos h] at hz
    exact Or.inr (Or.inl (by linarith only [hz]))
  have hp := (abs_nonneg _).trans_lt (hx.trans_le (mul_le_of_le_one_right hs (sin_le_one _)))
  refine Or.inr (Or.inr ⟨hp,?_⟩)
  have he : z.im - (center s T β).im = √(s^2-z.re^2) := by
    rw [hz,pivotHeight,profile_arc hx.le]
    unfold center
    dsimp only
    ring
  rw [← sq_eq_sq₀ dist_nonneg hs,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,he,← sq (√_),sq_sqrt (profile_radicand hs hx.le)]
  simp [center,sq]

private theorem center_ne (hs : 0 < s) (hb : β ∈ Icc 0 (π/2))
    (hz : z.im = pivotHeight s T β z.re) : z ≠ center s T β := by
  have ht := sin_nonneg_of_nonneg_of_le_pi (div_nonneg hb.1 two_pos.le)
    ((pivot_half_angle hb).2.trans (half_lt_self pi_pos)).le
  have he : |(0:ℝ)| ≤ s*sin (β/2) := by rw [abs_zero]; exact mul_nonneg hs.le ht
  intro h
  subst z
  simp only [center,pivotHeight,profile_arc he,zero_pow (by decide : 2 ≠ 0),
    sub_zero,sqrt_sq hs.le] at hz
  linarith only [hz,hs]

theorem edge_untied (hs : 0 ≤ s) (hb : β ∈ Icc 0 (π/2)) (T : ℝ) :
    Fillet.UntiedEdge (pivotHeight s T β) := by
  intro z hz
  have hl := ae_avoid_line z (tan (β/2)) 1 (tan (β/2)*T) (.inr one_ne_zero)
  have hr := ae_avoid_line z (-tan (β/2)) 1 (tan (β/2)*T) (.inr one_ne_zero)
  have hc : ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 → 0 < s →
      dist (z + rotation a (embed i)) (center s T β) ≠ s := by
    by_cases hp : 0 < s
    · filter_upwards [ae_avoid_circle (r := s) (center_ne hp hb hz)] with a ha i hi _
      exact ha i hi
    exact .of_forall fun _ _ _ h => False.elim (hp h)
  filter_upwards [hl,hr,hc] with a h₁ h₂ h₃ i hi he
  rcases edge_class hs hb he with h|h|h
  · exact h₁ i hi h
  · exact h₂ i hi h
  exact h₃ i hi h.1 h.2

end UniqueCFT.Entropy.Sweep.Shoulder.Corner.Pivot
end
