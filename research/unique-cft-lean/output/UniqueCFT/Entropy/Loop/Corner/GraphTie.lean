module

public import UniqueCFT.Entropy.Loop.Corner.Graph
public import UniqueCFT.Entropy.Repair.Tie
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A shifted profile has only two affine lines and one circle of
possible ties. The single height at the circle center can be discarded
also for a sharp corner. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Real Set MeasureTheory

variable {s β : ℝ} {z : ℂ}

private theorem profile_location (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (d : ℝ)
    (hz : z.re = -profile s β (-z.im-d)) :
    cos (β/2)*z.re + sin (β/2)*z.im = -s - sin (β/2)*d ∨
    cos (β/2)*z.re + -sin (β/2)*z.im = -s + sin (β/2)*d ∨
    dist z (Complex.mk 0 (-d)) = s := by
  rcases le_or_gt |-z.im-d| (s*sin (β/2)) with hy|hy
  · right; right
    rw [profile_arc hy] at hz
    rw [← sq_eq_sq₀ dist_nonneg hs,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im]
    dsimp only
    rw [sub_zero,hz,neg_mul_neg,← sq,sq_sqrt (profile_radicand hs hy)]
    ring
  rw [profile_tail hy] at hz
  have hc := half_cos_pos hb
  have he := congrArg (cos (β/2) * ·) hz
  rw [mul_neg,mul_div_cancel₀ _ hc.ne'] at he
  rcases le_total 0 (-z.im-d) with h|h
  · rw [abs_of_nonneg h] at he
    exact Or.inl (by linarith only [he])
  rw [abs_of_nonpos h] at he
  exact Or.inr (Or.inl (by linarith only [he]))

theorem profile_untied (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (H d : ℝ) :
    UntiedFront H (fun y => profile s β (y-d)) := by
  filter_upwards [ae_restrict_of_ae (volume.ae_ne d)] with y hy
  let z := Complex.mk (-profile s β (y-d)) (-y)
  have hz : z ≠ Complex.mk 0 (-d) := fun h => hy (neg_injective (congrArg Complex.im h))
  have hc := (half_cos_pos hb).ne'
  have hl := ae_avoid_line z (cos (β/2)) (sin (β/2)) (-s - sin (β/2)*d) (.inl hc)
  have hr := ae_avoid_line z (cos (β/2)) (-sin (β/2)) (-s + sin (β/2)*d) (.inl hc)
  filter_upwards [hl,hr,ae_avoid_circle (r := s) hz] with a h₁ h₂ h₃ i hi
  intro q _ he
  rcases profile_location hs hb d he with h|h|h
  · exact h₁ i hi h
  · exact h₂ i hi h
  exact h₃ i hi h

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
