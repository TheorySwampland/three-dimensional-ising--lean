module

public import UniqueCFT.Entropy.Loop.Fillet.Arrival
public import UniqueCFT.Entropy.Loop.Fillet.Tangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a boundary point, neither circular center coincides with the
observation site. Apart from the two possible circle ties only the
two horizontal continuing lines remain. This includes zero opening. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real MeasureTheory

variable {s u β : ℝ} {z : ℂ}

private theorem arc_distance {x y R : ℝ} (hr : 0 < R)
    (hx : (z.re-x)^2 ≤ R^2) (hy : (z.im-y)^2 = (√(R^2-(z.re-x)^2))^2) :
    dist z (Complex.mk x y) = R := by
  rw [sq_sqrt (sub_nonneg.mpr hx)] at hy
  rw [← sq_eq_sq₀ dist_nonneg hr.le,dist_eq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  dsimp only
  linarith only [hy]

private theorem located (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Icc 0 (1/2:ℝ))
    (hz : z.im = height s u β z.re) :
    z.im = depth s u β ∨ z.im = 0 ∨
      dist z (Complex.mk (-((s+u)*sin β)) (depth s u β - s)) = s ∨
      dist z (Complex.mk 0 u) = u := by
  rcases le_or_gt z.re (-((s+u)*sin β)) with h₁|h₁
  · exact Or.inl (hz.trans (height_left h₁))
  right
  rcases le_or_gt z.re (-(u*sin β)) with h₂|h₂
  · have hx : coord s u β z.re ∈ Icc 0 (s*sin β) := by
      unfold coord
      exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
    rw [height_middle hs hx,arcHeight] at hz
    right; left
    apply arc_distance hs
    · rw [sub_neg_eq_add]
      exact pow_le_pow_left₀ hx.1 (hx.2.trans (mul_le_of_le_one_right hs.le (sin_le_one β))) 2
    rw [hz,sub_neg_eq_add,coord,add_sub_cancel_left]
  rw [height_right hs hu ⟨hb.1,angle_small hb⟩ h₂.le,fixedHeight] at hz
  split at hz
  · rename_i h₃
    right; right
    apply arc_distance hu
    · rw [sub_zero,← neg_sq]
      exact pow_le_pow_left₀ (neg_nonneg.mpr h₃)
        ((show -z.re ≤ u*sin β by linarith only [h₂]).trans
          (mul_le_of_le_one_right hu.le (sin_le_one β))) 2
    rw [hz,drop,neg_sq,sub_zero]
    ring
  exact Or.inl hz

theorem height_untied (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Icc 0 (1/2:ℝ)) :
    UntiedEdge (height s u β) := by
  intro z hz
  have hl : z ≠ Complex.mk (-((s+u)*sin β)) (depth s u β - s) := by
    rintro rfl
    dsimp only at hz
    rw [height_left (le_refl _)] at hz
    linarith only [hs,hz]
  have hr : z ≠ Complex.mk 0 u := by
    rintro rfl
    dsimp only at hz
    have hx := neg_nonpos.mpr (mul_nonneg hu.le (angle_sin hb))
    rw [height_right hs hu ⟨hb.1,angle_small hb⟩ hx,fixedHeight,ite_eq_left (le_refl _),
      drop,neg_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,sqrt_sq hu.le,sub_self] at hz
    exact hu.ne' hz
  have ha (d : ℝ) := ae_avoid_line z 0 1 d (.inr one_ne_zero)
  filter_upwards [ha (depth s u β),ha 0,ae_avoid_circle (r := s) hl,
    ae_avoid_circle (r := u) hr] with v h₁ h₂ h₃ h₄ i hi h
  rcases located hs hu hb h with h|h|h|h
  · exact h₁ i hi (by rw [zero_mul,zero_add,one_mul,h])
  · exact h₂ i hi (by rw [zero_mul,zero_add,one_mul,h])
  · exact h₃ i hi h
  · exact h₄ i hi h

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
