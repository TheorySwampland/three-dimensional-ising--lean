module

public import UniqueCFT.Entropy.Splice.Inward.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strict contraction of the small hole for both choices of the front
wing. Its complement therefore expands toward the true open window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Real Metric Anchor

variable (p : Track) {z : ℂ} {k : ℝ} {i : Bool}

private theorem lift_convex (hk : k ∈ Ioo 0 (1:ℝ)) (z : ℂ) :
    ‖lift p.r p.b k z‖^2 ≤ k*‖z‖^2+(1-k)*(5*(p.b*p.r)^2) := by
  rw [lift_sq]
  exact sub_le_self _ (mul_nonneg (mul_nonneg hk.1.le (sub_nonneg.mpr hk.2.le)) (sq_nonneg _))

theorem push_top (hk : k ∈ Ioo 0 (1:ℝ))
    (hu : (curvature-1)*‖z‖^2 ≤ 2*p.r*z.im) :
    (curvature-1)*‖lift p.r p.b k z‖^2 < 2*p.r*(lift p.r p.b k z).im := by
  have hh := mul_le_mul_of_nonneg_left (p.lift_convex hk z)
    (show 0 ≤ curvature-1 by norm_num [curvature])
  have hl : (curvature-1)*(5*(p.b*p.r)^2) < 2*p.r*(p.b*p.r) := by
    linarith only [mul_le_mul_of_nonneg_right p.tight_width p.length.le,sq_pos_of_pos p.length,
      mul_pos p.rad p.length]
  rw [lift_im]
  linarith only [hh,mul_le_mul_of_nonneg_left hu hk.1.le,mul_lt_mul_of_pos_left hl (sub_pos.mpr hk.2)]

theorem push_far (hk : k ∈ Ioo 0 (1:ℝ))
    (hu : ‖z‖^2 ≤ 4*(p.b*p.r)*z.re) :
    ‖lift p.r p.b k z‖^2 < 4*(p.b*p.r)*(lift p.r p.b k z).re := by
  rw [lift_re]
  linarith only [p.lift_convex hk z,mul_le_mul_of_nonneg_left hu hk.1.le,
    mul_pos (sub_pos.mpr hk.2) (sq_pos_of_pos p.length)]

theorem push_upper (hk : k ∈ Ioo 0 (1:ℝ)) (hu : ‖z‖^2 ≤ 2*p.s*z.im) :
    ‖lift p.r p.b k z‖^2 < 2*p.s*(lift p.r p.b k z).im := by
  have hl : 5*(p.b*p.r)^2 < 2*p.s*(p.b*p.r) := by
    linarith only [mul_le_mul_of_nonneg_right (p.width.trans p.upper) p.length.le,
      sq_pos_of_pos p.length]
  rw [lift_im]
  linarith only [p.lift_convex hk z,mul_le_mul_of_nonneg_left hu hk.1.le,
    mul_lt_mul_of_pos_left hl (sub_pos.mpr hk.2)]

theorem cavity_contract (hk : k ∈ Ioo 0 (1:ℝ)) (hz : z ∈ cavity p.r p.b p.s p.d i) :
    lift p.r p.b k z ∈ innerCavity p.r p.b p.s p.d i := by
  rcases le_or_gt ((curvature-1)*‖z‖^2) (2*p.r*z.im) with hu|hu
  · exact Or.inl (p.push_top hk hu)
  obtain ⟨hd,hb,hs,ht⟩ := hz.resolve_left hu.not_ge
  obtain ⟨hx,hy,hn⟩ := p.slope_bound hd hb hu
  exact Or.inr ⟨p.push_lower hk hn hd,p.push_far hk hb,
    hs.imp (p.push_depth hk hx hy) (p.push_upper hk),fun hi => p.push_near hk hx hy (ht hi)⟩

theorem cavity_escape (hk : 1 < k) (hz : z ∉ innerCavity p.r p.b p.s p.d i) :
    lift p.r p.b k z ∉ cavity p.r p.b p.s p.d i := by
  intro he
  have hp := zero_lt_one.trans hk
  have hh := p.cavity_contract (k := k⁻¹) ⟨inv_pos.mpr hp,inv_lt_one_of_one_lt₀ hk⟩ he
  rw [lift_inverse hp.ne'] at hh
  exact hz hh

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
