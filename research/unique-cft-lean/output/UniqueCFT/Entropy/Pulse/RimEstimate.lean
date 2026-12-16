module

public import UniqueCFT.Entropy.Pulse.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive separation of the initial rim midpoint

Before outward distance R the quadratic lower bound is completed to a
square. Beyond R the linear term already has the favorable sign.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

variable {R a K u w : ℝ} {b c : ℝ → ℝ}

theorem drift_short (hc : ∀ t, HasDerivAt c (2 * b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x-y|) (hc₀ : c 0 = 0) (hb₀ : b 0 = 0)
    (ha : 0 ≤ a) (hr : a ≤ R) :
    |2*(a-R)*b a - c a| ≤ K*(R^2-(a-R)^2) := by
  have h := quadratic_error hc hb 0 a
  rw [hc₀, hb₀, mul_zero, sub_zero, sub_zero, sub_zero] at h
  have h' := hb a 0
  rw [hb₀, sub_zero, sub_zero, abs_of_nonneg ha] at h'
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonpos (sub_nonpos.mpr hr)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h' ?_) h).trans_eq (by ring)
  exact mul_nonneg (by norm_num) (neg_nonneg.mpr (sub_nonpos.mpr hr))

theorem drift_long (hc : ∀ t, HasDerivAt c (2 * b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x-y|) (hc₀ : c 0 = 0) (hb₀ : b 0 = 0)
    (R a : ℝ) : |2*(a-R)*b a - c a| ≤ K*(R^2+(a-R)^2) := by
  have h := quadratic_error hc hb 0 R
  rw [hc₀, hb₀, mul_zero, sub_zero, sub_zero, sub_zero] at h
  have h' := quadratic_error hc hb a R
  rw [show 2*(a-R)*b a - c a = (c R - c a - 2*(R-a)*b a) - c R by ring]
  exact (abs_sub _ _).trans ((add_le_add h' h).trans_eq (by ring))

theorem rim_estimate (hc : ∀ t, HasDerivAt c (2 * b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x-y|) (hc₀ : c 0 = 0) (hb₀ : b 0 = 0)
    (hR : 0 < R) (hK : 0 ≤ K) (hk : K*R < 1) (ha : 0 ≤ a)
    (hu : |u| ≤ R) (hw : 0 ≤ w) (hw' : w^2+u^2=R^2) (hn : u ≠ 0) :
    0 < R^2+(a-R)^2+2*w*(a-R)+(2*(a-R)*b a - c a)*u := by
  let r := K*|u|
  have hr : r < 1 := (mul_le_mul_of_nonneg_left hu hK).trans_lt hk
  have hr₀ : 0 ≤ r := mul_nonneg hK (abs_nonneg _)
  have hu' : (r*R)^2 < u^2 := by
    have hl : r*R < |u| := by
      rw [show r*R = (K*R)*|u| by unfold r; ring]
      exact mul_lt_of_lt_one_left (abs_pos.mpr hn) hk
    exact (pow_lt_pow_left₀ hl (mul_nonneg hr₀ hR.le) (by decide : 2 ≠ 0)).trans_eq (sq_abs u)
  have hlow := neg_le_abs ((2*(a-R)*b a - c a)*u)
  rw [abs_mul] at hlow
  rcases le_total a R with h | h
  · have he := mul_le_mul_of_nonneg_right (drift_short hc hb hc₀ hb₀ ha h) (abs_nonneg u)
    rw [show K*(R^2-(a-R)^2)*|u| = r*(R^2-(a-R)^2) by unfold r; ring] at he
    have hpos : 0 < R^2+(a-R)^2+2*w*(a-R)-r*(R^2-(a-R)^2) := by
      apply pos_of_mul_pos_right (a := 1+r) _ (by linarith only [hr₀])
      linarith only [hw', hu', sq_nonneg (w+(1+r)*(a-R))]
    linarith only [hpos, hlow, he]
  · have he := mul_le_mul_of_nonneg_right (drift_long hc hb hc₀ hb₀ R a) (abs_nonneg u)
    rw [show K*(R^2+(a-R)^2)*|u| = r*(R^2+(a-R)^2) by unfold r; ring] at he
    have hpos := mul_pos (sub_pos.mpr hr) (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR)
      (sq_nonneg (a-R)))
    linarith only [hpos, hlow, he, mul_nonneg hw (sub_nonneg.mpr h)]

end UniqueCFT.Entropy.Pulse
end
